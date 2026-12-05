module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2505_23609.Defs

/-!
# Dynamic-Programming Precomputation of $s^{(k)}$ for the Doubly-Reduced $k$-Spectrum

Fourier factorization of the right-averaged correlation function $s^{(k)}$ and correctness of
the divide-and-conquer dynamic-programming precomputation over the seven double-coset
representatives of $S_{n-2} \backslash S_n / S_{n-2}$ for `arXiv:2505.23609v1` (Algorithm 2,
Section 6, Appendix C), proved under standard Lean axioms.

Also establishes agreement with the outgoing-sum formula on symmetric pair functions
(undirected graphs) and provides concrete loopless $\{0, 1\}$-graph counterexamples for
directed graphs under the outgoing sum and for repeated occurrences of the seventh double-coset
representative $g_7$ when $n \ge 5$.
-/

public section
open scoped BigOperators Nat
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation

/-! ### Part 1: Right Invariance and Fourier Transform of $s^{(k)}$ -/

section SPrecompFourier

/-- Right-$H$-invariance of `sPrecompGeneral`: multiplying $\sigma$ on the right by $h_0 \in H$
leaves $s^{(k)}_{J, H}(G_{k-2}, \sigma)$ unchanged. -/
theorem sPrecompGeneral_rightInvariant {G : Type*} [Group G] (k d : ℕ) (hk : 2 ≤ k)
    (f : G → Fin d → ℂ) (H : Subgroup G) [Fintype H] (Gtuple : Fin (k - 2) → G)
    (J : Fin (k - 1) → Fin d) (σ : G) (h₀ : H) :
    sPrecompGeneral k d hk f H Gtuple J (σ * h₀.1) =
      sPrecompGeneral k d hk f H Gtuple J σ := by
  rw [sPrecompGeneral_def, sPrecompGeneral_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun h ↦ by simp [mul_assoc]

/-- Normalized Fourier transform of `sPrecompGeneral`: averaging $r^{(k)}_J$ on the right over
$H$ composes $\widehat{r}^{(k)}_J(G_{k-2}, \rho)$ on the right with $\tau_H(\rho)$. -/
theorem normalizedFourierTransform_sPrecompGeneral {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ)
    (H : Subgroup G) [Fintype H] (Gtuple : Fin (k - 2) → G) (J : Fin (k - 1) → Fin d)
    (ρ : Representation ℂ G V) :
    normalizedFourierTransform (sPrecompGeneral k d hk f H Gtuple J) ρ =
      kSpectrumRFactor k d hk f Gtuple J ρ ∘ₗ subgroupTrivialProjector ρ H := by
  ext v
  simp only [normalizedFourierTransform_apply, sPrecompGeneral_def, LinearMap.comp_apply,
    kSpectrumRFactor_def, subgroupTrivialProjector_apply, map_smul, map_sum]
  simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  have hterm : ∀ h : H, (∑ σ : G, (Fintype.card G : ℂ)⁻¹ •
      ((Fintype.card H : ℂ)⁻¹ * kSpectrumRFun k d hk f Gtuple J (σ * h.1)) • ρ σ v) =
      ∑ g : G, (Fintype.card G : ℂ)⁻¹ • kSpectrumRFun k d hk f Gtuple J g •
        (Fintype.card H : ℂ)⁻¹ • ρ g (ρ h⁻¹.1 v) := fun h ↦
    Fintype.sum_equiv (Equiv.mulRight h.1) _ _ fun σ ↦ by
      simp only [Equiv.coe_mulRight, ← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv,
        mul_inv_cancel_right]
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Fintype.sum_equiv (Equiv.inv H) _ _ fun h ↦ ?_
  simp only [Equiv.inv_apply, smul_smul]; congr 1; ring

/-- For right-$S_{n-2}$-invariant $f$, `sPrecomp` agrees with `sPrecompGeneral` over
`Equiv.Perm.finTwoLastStabilizer n`. -/
theorem sPrecomp_eq_sPrecompGeneral {n : ℕ} (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) :
    sPrecomp k d hk f Gtuple J σ =
      sPrecompGeneral k d hk f (Perm.finTwoLastStabilizer n) Gtuple J σ := by
  rw [sPrecomp_def, sPrecompGeneral_def]
  have hsum : (∑ h : Perm.finTwoLastStabilizer n,
      kSpectrumRFun k d hk f Gtuple J (σ * h.1)) =
      f σ (J ⟨k - 2, by omega⟩) * ∑ h : Perm.finTwoLastStabilizer n,
        ∏ l : Fin (k - 2), f (σ * h.1 * Gtuple l) (J (Fin.castLE (by omega) l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [kSpectrumRFun_apply, isRightTwoLastInvariant_iff.mp hf σ h]; rfl
  rw [hsum]; ring

/-- Right-$S_{n-2}$-invariance of `sPrecomp` for right-$S_{n-2}$-invariant $f$. -/
theorem isRightTwoLastInvariant_sPrecomp {n : ℕ} (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (J : Fin (k - 1) → Fin d) :
    IsRightTwoLastInvariant (sPrecomp k d hk f Gtuple J) := by
  rw [isRightTwoLastInvariant_iff]; intro σ h₀
  rw [sPrecomp_eq_sPrecompGeneral k d hk hf, sPrecomp_eq_sPrecompGeneral k d hk hf,
    sPrecompGeneral_rightInvariant]

/-- Normalized Fourier transform of `sPrecomp` on $S_n$: for right-$S_{n-2}$-invariant $f$,
$\widehat{s}^{(k)}_J(G_{k-2}, \rho) =
\widehat{r}^{(k)}_J(G_{k-2}, \rho) \circ \tau_{S_{n-2}}(\rho)$. -/
theorem normalizedFourierTransform_sPrecomp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (k d : ℕ) (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (J : Fin (k - 1) → Fin d)
    (ρ : Representation ℂ (Perm (Fin n)) V) :
    normalizedFourierTransform (sPrecomp k d hk f Gtuple J) ρ =
      kSpectrumRFactor k d hk f Gtuple J ρ ∘ₗ
        subgroupTrivialProjector ρ (Perm.finTwoLastStabilizer n) := by
  rw [funext (sPrecomp_eq_sPrecompGeneral k d hk hf Gtuple J),
    normalizedFourierTransform_sPrecompGeneral]

/-- Reformulation of `normalizedFourierTransform_sPrecomp` in terms of
`reducedKSpectrumRFactor`. -/
theorem normalizedFourierTransform_sPrecomp_eq_reducedKSpectrumRFactor {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (k d : ℕ) (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ}
    (hf : IsRightTwoLastInvariant f) (Gtuple : Fin (k - 2) → Perm (Fin n))
    (J : Fin (k - 1) → Fin d) (ρ : Representation ℂ (Perm (Fin n)) V) :
    normalizedFourierTransform (sPrecomp k d hk f Gtuple J) ρ =
      reducedKSpectrumRFactor k d hk f Gtuple J ρ (Perm.finTwoLastStabilizer n) := by
  rw [normalizedFourierTransform_sPrecomp k d hk hf, reducedKSpectrumRFactor_def]

/-- Factorization of `doublyReducedKSpectrum` via the normalized Fourier transform of
`sPrecomp` and a single-orbit transform. -/
theorem doublyReducedKSpectrum_eq_adjoint_sPrecomp_comp {n : ℕ} (hn : 4 ≤ n) (k d : ℕ)
    (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) (lam : n.Partition) (I : Fin k → Fin d) :
    doublyReducedKSpectrum hn k d hk f S lam I =
      (normalizedFourierTransform
          (sPrecomp k d hk f (combDoubleCosetTuple hn k S) (fun l ↦ I ⟨l.1, by omega⟩))
          lam.spechtUnitaryRep).adjoint ∘ₗ
        normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩))
          lam.spechtUnitaryRep := by
  rw [doublyReducedKSpectrum_def, reducedKSpectrum_def,
    normalizedFourierTransform_sPrecomp_eq_reducedKSpectrumRFactor k d hk hf]

end SPrecompFourier

/-! ### Part 2: Dynamic-Programming Tables $F, P, Q$ and Precomputation Procedure -/

section DynamicProgrammingDefs

/-- Evaluation of a multi-orbit function on ordered distinct pairs $(a, b)$ ($a \ne b$) via a
coset representative of `Equiv.Perm.leftCosetEquivDistinctPair`. -/
noncomputable def pairEval {n d : ℕ} (hn : 2 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (a b : Fin n) (hab : a ≠ b) : ℂ :=
  f (Quotient.out ((Perm.leftCosetEquivDistinctPair n hn).symm ⟨(a, b), hab⟩)) i

theorem pairEval_def {n d : ℕ} (hn : 2 ≤ n) (f : Perm (Fin n) → Fin d → ℂ) (i : Fin d) :
    pairEval hn f i = fun a b hab ↦
      f (Quotient.out ((Perm.leftCosetEquivDistinctPair n hn).symm ⟨(a, b), hab⟩)) i := (rfl)

private lemma perm_sub_two_ne_sub_one {n : ℕ} (hn : 2 ≤ n) (τ : Perm (Fin n)) :
    τ ⟨n - 2, by omega⟩ ≠ τ ⟨n - 1, by omega⟩ := fun h ↦ by
  have hval := congrArg Fin.val (τ.injective h); simp only at hval; omega

theorem pairEval_apply_perm {n d : ℕ} (hn : 2 ≤ n) {f : Perm (Fin n) → Fin d → ℂ}
    (hf : IsRightTwoLastInvariant f) (i : Fin d) (τ : Perm (Fin n))
    (hne : τ ⟨n - 2, by omega⟩ ≠ τ ⟨n - 1, by omega⟩) :
    pairEval hn f i (τ ⟨n - 2, by omega⟩) (τ ⟨n - 1, by omega⟩) hne = f τ i := by
  rw [pairEval_def]; dsimp only
  set q : Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n := QuotientGroup.mk τ
  have hpair : (Perm.leftCosetEquivDistinctPair n hn).symm
      ⟨(τ ⟨n - 2, by omega⟩, τ ⟨n - 1, by omega⟩), hne⟩ = q := by
    apply (Perm.leftCosetEquivDistinctPair n hn).injective; rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Perm.leftCosetEquivDistinctPair_apply n hn τ).symm
  rw [hpair]
  have hmem : τ⁻¹ * Quotient.out q ∈ Perm.finTwoLastStabilizer n :=
    QuotientGroup.eq.mp (Quotient.out_eq q).symm
  have hout : Quotient.out q =
      τ * (⟨τ⁻¹ * Quotient.out q, hmem⟩ : Perm.finTwoLastStabilizer n).1 := by simp
  rw [hout, isRightTwoLastInvariant_iff.mp hf]

theorem pairEval_graphFunction {n d : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin d) (a b : Fin n) (hab : a ≠ b) :
    pairEval hn (fun g _ ↦ graphFunction hn A g) i a b hab = A b a := by
  obtain ⟨ha, hb⟩ := Perm.leftCosetEquivDistinctPair_symm_apply_pair n hn a b hab
  simp [pairEval_def, graphFunction_apply, ha, hb]

/-- Partial sum $F_i(v) = \sum_{u \ne v} f'_i(u, v)$ over the first pair coordinate $u \ne v$
for any $v \in \mathrm{Fin}\,n$ ($n \ge 4$). -/
noncomputable def dpSumF {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (v : Fin n) : ℂ :=
  ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i u.1 v u.2

theorem dpSumF_def {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ) (i : Fin d) :
    dpSumF hn f i = fun v ↦
      ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i u.1 v u.2 := (rfl)

@[simp, grind =]
theorem dpSumF_apply {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (v : Fin n) :
    dpSumF hn f i v = ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i u.1 v u.2 := (rfl)

/-- Seven dynamic-programming fiber terms $P_i(g_r, \sigma, j)$ ($r \in \mathrm{Fin}\,7$,
$j \in \mathrm{Fin}\,(n - 2)$, $n \ge 4$) corresponding to the canonical double-coset
representatives in `Equiv.Perm.doubleCosetRep`. -/
noncomputable def dpTermP {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (r : Fin 7) (σ : Perm (Fin n)) (j : Fin (n - 2)) : ℂ :=
  let c₂ : Fin n := ⟨n - 2, by omega⟩
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  let jFin : Fin n := ⟨j.1, by omega⟩
  if r.1 = 0 then f σ i
  else if r.1 = 1 then f (σ * swap c₂ c₁) i
  else if r.1 = 2 then f (σ * swap c₂ jFin) i
  else if r.1 = 3 then f (σ * swap c₁ jFin) i
  else if r.1 = 4 then f (σ * (swap jFin c₁ * swap jFin c₂)) i
  else if r.1 = 5 then f (σ * (swap jFin c₂ * swap jFin c₁)) i
  else ((n - 3 : ℕ) : ℂ)⁻¹ *
    (dpSumF hn f i (σ jFin) - f (σ * swap c₁ jFin) i -
      f (σ * (swap jFin c₁ * swap jFin c₂)) i)

theorem dpTermP_def {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (r : Fin 7) :
    dpTermP hn f i r = fun σ j ↦
      let c₂ : Fin n := ⟨n - 2, by omega⟩
      let c₁ : Fin n := ⟨n - 1, by omega⟩
      let jFin : Fin n := ⟨j.1, by omega⟩
      if r.1 = 0 then f σ i
      else if r.1 = 1 then f (σ * swap c₂ c₁) i
      else if r.1 = 2 then f (σ * swap c₂ jFin) i
      else if r.1 = 3 then f (σ * swap c₁ jFin) i
      else if r.1 = 4 then f (σ * (swap jFin c₁ * swap jFin c₂)) i
      else if r.1 = 5 then f (σ * (swap jFin c₂ * swap jFin c₁)) i
      else ((n - 3 : ℕ) : ℂ)⁻¹ *
        (dpSumF hn f i (σ jFin) - f (σ * swap c₁ jFin) i -
          f (σ * (swap jFin c₁ * swap jFin c₂)) i) := (rfl)

@[simp, grind =] theorem dpTermP_zero {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) : dpTermP hn f i 0 σ j = f σ i := (rfl)

@[simp, grind =] theorem dpTermP_one {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 1 σ j = f (σ * swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) i := (rfl)

@[simp, grind =] theorem dpTermP_two {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 2 σ j = f (σ * swap ⟨n - 2, by omega⟩ ⟨j.1, by omega⟩) i := (rfl)

@[simp, grind =] theorem dpTermP_three {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 3 σ j = f (σ * swap ⟨n - 1, by omega⟩ ⟨j.1, by omega⟩) i := (rfl)

@[simp, grind =] theorem dpTermP_four {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 4 σ j = f (σ * (swap ⟨j.1, by omega⟩ ⟨n - 1, by omega⟩ *
      swap ⟨j.1, by omega⟩ ⟨n - 2, by omega⟩)) i := (rfl)

@[simp, grind =] theorem dpTermP_five {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 5 σ j = f (σ * (swap ⟨j.1, by omega⟩ ⟨n - 2, by omega⟩ *
      swap ⟨j.1, by omega⟩ ⟨n - 1, by omega⟩)) i := (rfl)

@[simp, grind =] theorem dpTermP_six {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermP hn f i 6 σ j = ((n - 3 : ℕ) : ℂ)⁻¹ *
      (dpSumF hn f i (σ ⟨j.1, by omega⟩) - dpTermP hn f i 3 σ j - dpTermP hn f i 4 σ j) :=
  (rfl)

/-- Dynamic-programming product-sum table
$Q_{I_{k-2}}(G_{k-2}, \sigma) = \sum_{j=0}^{n-3} \prod_{l=0}^{k-3} P_{I_l}(g_l, \sigma, j)$. -/
noncomputable def dpProdQ {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) (σ : Perm (Fin n)) : ℂ :=
  ∑ j : Fin (n - 2), ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j

theorem dpProdQ_def {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) :
    dpProdQ hn k d f Isub Gidx = fun σ ↦
      ∑ j : Fin (n - 2), ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j := (rfl)

@[simp, grind =]
theorem dpProdQ_apply {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) (σ : Perm (Fin n)) :
    dpProdQ hn k d f Isub Gidx σ =
      ∑ j : Fin (n - 2), ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j := (rfl)

/-- Dynamic-programming precomputation formula
$f_{J_{k-2}}(\sigma) \, (n - 2)^{-1} \, Q_{(J_0, \dots, J_{k-3})}(G_{k-2}, \sigma)$ ($n \ge 4$,
$k \ge 2$). -/
noncomputable def algPrecomputeS {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → Fin d → ℂ) (Gidx : Fin (k - 2) → Fin 7)
    (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) : ℂ :=
  f σ (J ⟨k - 2, by omega⟩) * ((n - 2 : ℕ) : ℂ)⁻¹ *
    dpProdQ hn k d f (fun l ↦ J (Fin.castLE (by omega) l)) Gidx σ

theorem algPrecomputeS_def {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → Fin d → ℂ) (Gidx : Fin (k - 2) → Fin 7)
    (J : Fin (k - 1) → Fin d) :
    algPrecomputeS hn k d hk f Gidx J = fun σ ↦
      f σ (J ⟨k - 2, by omega⟩) * ((n - 2 : ℕ) : ℂ)⁻¹ *
        dpProdQ hn k d f (fun l ↦ J (Fin.castLE (by omega) l)) Gidx σ := (rfl)

@[simp, grind =]
theorem algPrecomputeS_apply {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → Fin d → ℂ) (Gidx : Fin (k - 2) → Fin 7)
    (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) :
    algPrecomputeS hn k d hk f Gidx J σ =
      f σ (J ⟨k - 2, by omega⟩) * ((n - 2 : ℕ) : ℂ)⁻¹ *
        dpProdQ hn k d f (fun l ↦ J (Fin.castLE (by omega) l)) Gidx σ := (rfl)

end DynamicProgrammingDefs

/-! ### Part 3: Fiber Sums over `finTwoLastStabilizer` and Precomputation Correctness -/

section PrecomputationCorrectness

private lemma apply_eq_of_sub_two_sub_one_eq {n d : ℕ} (hn : 2 ≤ n)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f) {α β : Perm (Fin n)}
    (h2 : α ⟨n - 2, by omega⟩ = β ⟨n - 2, by omega⟩)
    (h1 : α ⟨n - 1, by omega⟩ = β ⟨n - 1, by omega⟩) (i : Fin d) :
    f α i = f β i := by
  have hmem : β⁻¹ * α ∈ Perm.finTwoLastStabilizer n := by
    rw [Perm.mem_finTwoLastStabilizer_iff_of_two_le hn, Perm.mul_apply, Perm.mul_apply,
      Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
    exact ⟨h2, h1⟩
  have heq : α = β * (⟨β⁻¹ * α, hmem⟩ : Perm.finTwoLastStabilizer n).1 := by simp
  rw [heq, isRightTwoLastInvariant_iff.mp hf]

/-- For each of the first six double-coset representatives $r \ne 6$, $f_i(\sigma h g_r)$ is
constant on the fiber $\{h \in S_{n-2} \mid h(n - 3) = j\}$ and equals `dpTermP`. -/
theorem factor_eq_dpTermP_of_ne_six {n d : ℕ} (hn : 4 ≤ n) {f : Perm (Fin n) → Fin d → ℂ}
    (hf : IsRightTwoLastInvariant f) (i : Fin d) {r : Fin 7} (hr : r ≠ 6)
    (σ : Perm (Fin n)) (j : Fin (n - 2)) {h : Perm.finTwoLastStabilizer n}
    (hj : h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩) :
    f (σ * h.1 * Perm.doubleCosetRep n hn r) i = dpTermP hn f i r σ j := by
  have hh2 := Perm.finTwoLastStabilizer_apply_sub_two (by omega) h.2
  have hh1 := Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2
  have hj2 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hj1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hc21 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h2 := Perm.doubleCosetRep_apply_sub_two n hn r
  have h1 := Perm.doubleCosetRep_apply_sub_one n hn r
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hr h2 h1 ⊢
  · rw [dpTermP_zero]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hh2]) (by simp only [Perm.mul_apply, h1, hh1]) i
  · rw [dpTermP_one]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hh1, Equiv.swap_apply_left])
      (by simp only [Perm.mul_apply, h1, hh2, Equiv.swap_apply_right]) i
  · rw [dpTermP_two]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hj, Equiv.swap_apply_left])
      (by simp only [Perm.mul_apply, h1, hh1,
        Equiv.swap_apply_of_ne_of_ne hc21.symm hj1.symm]) i
  · rw [dpTermP_three]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hh2, Equiv.swap_apply_of_ne_of_ne hc21 hj2.symm])
      (by simp only [Perm.mul_apply, h1, hj, Equiv.swap_apply_left]) i
  · rw [dpTermP_four]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hh1, Equiv.swap_apply_right, Equiv.swap_apply_left])
      (by simp only [Perm.mul_apply, h1, hj, Equiv.swap_apply_of_ne_of_ne hj1.symm hc21.symm,
        Equiv.swap_apply_right]) i
  · rw [dpTermP_five]; exact apply_eq_of_sub_two_sub_one_eq (by omega) hf
      (by simp only [Perm.mul_apply, h2, hj, Equiv.swap_apply_of_ne_of_ne hj2.symm hc21,
        Equiv.swap_apply_right])
      (by simp only [Perm.mul_apply, h1, hh2, Equiv.swap_apply_right, Equiv.swap_apply_left]) i
  · exact absurd rfl hr

private def twoLastParamEquiv {n : ℕ} (hn : 4 ≤ n) :
    (Fin ((n - 4) + 2) × Fin ((n - 4) + 1)) × Perm (Fin (n - 4)) ≃
      Perm.finTwoLastStabilizer n :=
  ((Perm.twoStepMulEquiv (n - 4)).trans
    (finCongr (by omega : (n - 4) + 2 = n - 2)).permCongr).trans
    (Perm.finCastSuccTwoEquiv n (by omega)).toEquiv

private lemma twoLastParamEquiv_apply_sub_three {n : ℕ} (hn : 4 ≤ n)
    (a : Fin ((n - 4) + 2)) (b : Fin ((n - 4) + 1)) (τ : Perm (Fin (n - 4))) :
    (twoLastParamEquiv hn ((a, b), τ)).1 ⟨n - 3, by omega⟩ = ⟨a.1, by omega⟩ := by
  simp only [twoLastParamEquiv, Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    Perm.coe_finCastSuccTwoEquiv_apply]
  rw [show (⟨n - 3, by omega⟩ : Fin n) = ⟨(⟨n - 3, by omega⟩ : Fin (n - 2)).1, by omega⟩ from
      rfl, Perm.finCastSuccTwoHom_apply_lt]
  apply Fin.ext; simp only [Equiv.permCongr_apply]
  have hlast : (finCongr (by omega : (n - 4) + 2 = n - 2)).symm ⟨n - 3, by omega⟩ =
      Fin.last ((n - 4) + 1) := Fin.ext (by simp; omega)
  rw [hlast, Perm.twoStepMulEquiv_apply, Perm.mul_apply, Perm.finCastSuccHom_apply_last,
    Perm.twoStepCosetRep_apply_last]; rfl

private lemma twoLastParamEquiv_apply_sub_four {n : ℕ} (hn : 4 ≤ n)
    (a : Fin ((n - 4) + 2)) (b : Fin ((n - 4) + 1)) (τ : Perm (Fin (n - 4))) :
    (twoLastParamEquiv hn ((a, b), τ)).1 ⟨n - 4, by omega⟩ =
      ⟨(a.succAbove b).1, by omega⟩ := by
  simp only [twoLastParamEquiv, Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    Perm.coe_finCastSuccTwoEquiv_apply]
  rw [show (⟨n - 4, by omega⟩ : Fin n) = ⟨(⟨n - 4, by omega⟩ : Fin (n - 2)).1, by omega⟩ from
      rfl, Perm.finCastSuccTwoHom_apply_lt]
  apply Fin.ext; simp only [Equiv.permCongr_apply]
  have hcs : (finCongr (by omega : (n - 4) + 2 = n - 2)).symm ⟨n - 4, by omega⟩ =
      (Fin.last (n - 4)).castSucc := Fin.ext (by simp)
  rw [hcs, Perm.twoStepMulEquiv_apply, Perm.mul_apply, Perm.finCastSuccHom_apply_castSucc,
    Perm.finCastSuccHom_apply_last, Perm.twoStepCosetRep_apply_succAbove]; rfl

private def fiberSubThreeEquiv {n : ℕ} (hn : 4 ≤ n) (j : Fin (n - 2)) :
    Fin ((n - 4) + 1) × Perm (Fin (n - 4)) ≃
      {h : Perm.finTwoLastStabilizer n // h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩} where
  toFun p := ⟨twoLastParamEquiv hn ((⟨j.1, by omega⟩, p.1), p.2),
    twoLastParamEquiv_apply_sub_three hn ⟨j.1, by omega⟩ p.1 p.2⟩
  invFun h := (((twoLastParamEquiv hn).symm h.1).1.2, ((twoLastParamEquiv hn).symm h.1).2)
  left_inv := fun ⟨b, τ⟩ ↦ by simp
  right_inv := fun ⟨h, hh⟩ ↦ by
    apply Subtype.ext; dsimp only
    set q := (twoLastParamEquiv hn).symm h
    have hq : twoLastParamEquiv hn q = h := (twoLastParamEquiv hn).apply_symm_apply h
    have ha : q.1.1 = ⟨j.1, by omega⟩ := by
      have h3 := twoLastParamEquiv_apply_sub_three hn q.1.1 q.1.2 q.2
      rw [hq, hh] at h3; exact Fin.ext (Fin.mk.inj h3.symm)
    have hq_eq : ((⟨j.1, by omega⟩, q.1.2), q.2) = q := by
      rcases q with ⟨⟨a, b⟩, τ⟩; dsimp only at ha ⊢; rw [ha]
    rw [hq_eq, hq]

private lemma card_filter_sub_three {n : ℕ} (hn : 4 ≤ n) (j : Fin (n - 2)) :
    ((Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
      (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩)).card = (n - 3)! := by
  rw [← Fintype.card_coe]
  let S := (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
    (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩)
  have heq : Fintype.card S =
      Fintype.card {h : Perm.finTwoLastStabilizer n //
        h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩} :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Fintype.card_congr (fiberSubThreeEquiv hn j).symm, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin,
    show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ]

private lemma dpSumF_sub_three_sub_four {n d : ℕ} (hn : 4 ≤ n)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpSumF hn f i (σ ⟨j.1, by omega⟩) - dpTermP hn f i 3 σ j - dpTermP hn f i 4 σ j =
      ∑ b : Fin ((n - 4) + 1),
        pairEval (by omega) f i
          (σ ⟨((⟨j.1, by omega⟩ : Fin ((n - 4) + 2)).succAbove b).1, by omega⟩)
          (σ ⟨j.1, by omega⟩)
          (fun h ↦ (Fin.succAbove_ne (⟨j.1, by omega⟩ : Fin ((n - 4) + 2)) b)
            (Fin.ext (Fin.mk.inj (σ.injective h)))) := by
  classical
  let jFin : Fin n := ⟨j.1, by omega⟩
  let c₂ : Fin n := ⟨n - 2, by omega⟩
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  let aj : Fin ((n - 4) + 2) := ⟨j.1, by omega⟩
  let term (x : Fin n) : ℂ :=
    if hx : x = jFin then 0
    else pairEval (by omega) f i (σ x) (σ jFin) (fun h ↦ hx (σ.injective h))
  have hsumF : dpSumF hn f i (σ jFin) = ∑ x : Fin n, term x := by
    rw [dpSumF_apply]
    let eSub : {x : Fin n // x ≠ jFin} ≃ {u : Fin n // u ≠ σ jFin} :=
      { toFun := fun x ↦ ⟨σ x.1, fun h ↦ x.2 (σ.injective h)⟩
        invFun := fun u ↦ ⟨σ⁻¹ u.1, fun h ↦ u.2 (by simpa using congrArg σ h)⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun u ↦ Subtype.ext (by simp) }
    rw [← Fintype.sum_equiv eSub
      (fun x : {x : Fin n // x ≠ jFin} ↦
        pairEval (by omega) f i (σ x.1) (σ jFin) (fun h ↦ x.2 (σ.injective h)))
      (fun u : {u : Fin n // u ≠ σ jFin} ↦ pairEval (by omega) f i u.1 (σ jFin) u.2)
      (fun _ ↦ rfl)]
    have hsub : (∑ x : {x : Fin n // x ≠ jFin},
        pairEval (by omega) f i (σ x.1) (σ jFin) (fun h ↦ x.2 (σ.injective h))) =
        ∑ x ∈ Finset.univ.erase jFin, term x := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase jFin)]
      refine Fintype.sum_equiv
        { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } _
        (fun x : Finset.univ.erase jFin ↦ term x.1) fun x ↦ ?_
      change pairEval (by omega) f i (σ x.1) (σ jFin) _ = term x.1
      simp only [term, x.2, ↓reduceDIte]
    rw [hsub]
    have hj0 : term jFin = 0 := by simp [term]
    rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ jFin), hj0, zero_add]
  let emb : Fin ((n - 4) + 2) ↪ Fin n :=
    ⟨fun a ↦ ⟨a.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hc₂_not : c₂ ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, c₂, Fin.ext_iff]
    rintro ⟨a, ha⟩; change a.1 = n - 2 at ha; have := a.isLt; omega
  have hc₁_not : c₁ ∉ insert c₂ (Finset.univ.map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, emb, c₁, c₂,
      Fin.ext_iff]
    rintro (h | ⟨a, ha⟩)
    · omega
    · change a.1 = n - 1 at ha; have := a.isLt; omega
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert c₁ (insert c₂ (Finset.univ.map emb)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff,
      emb, c₁, c₂, Fin.ext_iff]
    rcases lt_or_ge x.1 ((n - 4) + 2) with hx | hx
    · exact Or.inr (Or.inr ⟨⟨x.1, hx⟩, rfl⟩)
    · have := x.isLt; omega
  have hsplit : (∑ x : Fin n, term x) =
      term c₁ + (term c₂ + ∑ a : Fin ((n - 4) + 2), term (emb a)) := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hc₁_not, Finset.sum_insert hc₂_not, Finset.sum_map]
  have haj0 : term (emb aj) = 0 := by change term jFin = 0; simp [term]
  have hsucc : (∑ a : Fin ((n - 4) + 2), term (emb a)) =
      ∑ b : Fin ((n - 4) + 1),
        pairEval (by omega) f i (σ ⟨(aj.succAbove b).1, by omega⟩) (σ jFin)
          (fun h ↦ (Fin.succAbove_ne aj b) (Fin.ext (Fin.mk.inj (σ.injective h)))) := by
    rw [Fin.sum_univ_succAbove (fun a ↦ term (emb a)) aj, haj0, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hne : (⟨(aj.succAbove b).1, by omega⟩ : Fin n) ≠ jFin := fun h ↦
      Fin.succAbove_ne aj b (Fin.ext (Fin.mk.inj h))
    change term ⟨(aj.succAbove b).1, by omega⟩ = _
    simp only [term, hne, ↓reduceDIte]
  have hjc₂ : jFin ≠ c₂ := by simp [jFin, c₂, Fin.ext_iff]; omega
  have hjc₁ : jFin ≠ c₁ := by simp [jFin, c₁, Fin.ext_iff]; omega
  have hc₂₁ : c₂ ≠ c₁ := by simp [c₂, c₁, Fin.ext_iff]; omega
  have htc₂ : term c₂ = dpTermP hn f i 3 σ j := by
    simp only [term, hjc₂.symm, ↓reduceDIte, dpTermP_three]
    let τ₃ := σ * swap c₁ jFin
    have hτ2 : τ₃ c₂ = σ c₂ := by
      simp [τ₃, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc₂₁ hjc₂.symm]
    have hτ1 : τ₃ c₁ = σ jFin := by simp [τ₃, Perm.mul_apply, Equiv.swap_apply_left]
    have hp := pairEval_apply_perm (by omega) hf i τ₃ (perm_sub_two_ne_sub_one (by omega) τ₃)
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ2, hτ1] at hp
    exact hp
  have htc₁ : term c₁ = dpTermP hn f i 4 σ j := by
    simp only [term, hjc₁.symm, ↓reduceDIte, dpTermP_four]
    let τ₄ := σ * (swap jFin c₁ * swap jFin c₂)
    have hτ2 : τ₄ c₂ = σ c₁ := by
      simp [τ₄, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hτ1 : τ₄ c₁ = σ jFin := by
      simp [τ₄, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjc₁.symm hc₂₁.symm,
        Equiv.swap_apply_right]
    have hp := pairEval_apply_perm (by omega) hf i τ₄ (perm_sub_two_ne_sub_one (by omega) τ₄)
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ2, hτ1] at hp
    exact hp
  rw [hsumF, hsplit, hsucc, htc₂, htc₁]; ring

/-- Single-factor fiber identity over `finTwoLastStabilizer n`: for any $r \in \mathrm{Fin}\,7$
and $j \in \mathrm{Fin}\,(n - 2)$, summing $f_i(\sigma h g_r)$ over all $h \in S_{n-2}$ mapping
$n - 3 \mapsto j$ equals $(n - 3)! \, P_i(g_r, \sigma, j)$. -/
theorem sum_fiber_finTwoLastStabilizer_eq_dpTermP {n d : ℕ} (hn : 4 ≤ n)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (i : Fin d) (r : Fin 7) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    (∑ h ∈ (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
        (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩),
      f (σ * h.1 * Perm.doubleCosetRep n hn r) i) =
      ((n - 3)! : ℂ) * dpTermP hn f i r σ j := by
  by_cases hr : r ≠ 6
  · rw [Finset.sum_congr rfl fun h hh ↦
        factor_eq_dpTermP_of_ne_six hn hf i hr σ j (Finset.mem_filter.mp hh).2,
      Finset.sum_const, card_filter_sub_three hn j, nsmul_eq_mul]
  · push Not at hr; subst hr
    let S := (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
      (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩)
    change (∑ h ∈ S, f (σ * h.1 * Perm.doubleCosetRep n hn 6) i) = _
    rw [← Finset.sum_coe_sort S]
    let eS : Fin ((n - 4) + 1) × Perm (Fin (n - 4)) ≃ S :=
      (fiberSubThreeEquiv hn j).trans
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.sum_equiv eS
      (fun p ↦ f (σ * (eS p).1.1 * Perm.doubleCosetRep n hn 6) i)
      (fun x : S ↦ f (σ * x.1.1 * Perm.doubleCosetRep n hn 6) i) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    let aj : Fin ((n - 4) + 2) := ⟨j.1, by omega⟩
    have hval : ∀ (b : Fin ((n - 4) + 1)) (τ : Perm (Fin (n - 4))),
        f (σ * (eS (b, τ)).1.1 * Perm.doubleCosetRep n hn 6) i =
          pairEval (by omega) f i (σ ⟨(aj.succAbove b).1, by omega⟩) (σ ⟨j.1, by omega⟩)
            (fun h ↦ (Fin.succAbove_ne aj b) (Fin.ext (Fin.mk.inj (σ.injective h)))) := by
      intro b τ; dsimp only [eS, fiberSubThreeEquiv, Equiv.trans_apply]
      let g := σ * (twoLastParamEquiv hn ((aj, b), τ)).1 * Perm.doubleCosetRep n hn 6
      have hg2 : g ⟨n - 2, by omega⟩ = σ ⟨(aj.succAbove b).1, by omega⟩ := by
        simp only [g, Perm.mul_apply, Perm.doubleCosetRep_six_apply_sub_two,
          twoLastParamEquiv_apply_sub_four]
      have hg1 : g ⟨n - 1, by omega⟩ = σ ⟨j.1, by omega⟩ := by
        simp only [g, Perm.mul_apply, Perm.doubleCosetRep_six_apply_sub_one,
          twoLastParamEquiv_apply_sub_three]; rfl
      have hp := pairEval_apply_perm (by omega) hf i g (perm_sub_two_ne_sub_one (by omega) g)
      simp only [hg2, hg1] at hp; exact hp.symm
    have hinner : ∀ b : Fin ((n - 4) + 1),
        (∑ τ : Perm (Fin (n - 4)), f (σ * (eS (b, τ)).1.1 * Perm.doubleCosetRep n hn 6) i) =
          ((n - 4)! : ℂ) * pairEval (by omega) f i (σ ⟨(aj.succAbove b).1, by omega⟩)
            (σ ⟨j.1, by omega⟩)
            (fun h ↦ (Fin.succAbove_ne aj b) (Fin.ext (Fin.mk.inj (σ.injective h)))) := by
      intro b; rw [Finset.sum_congr rfl fun τ _ ↦ hval b τ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ hinner b, ← Finset.mul_sum,
      ← dpSumF_sub_three_sub_four hn hf i σ j, dpTermP_six]
    have hfacN : (n - 3)! = (n - 3) * (n - 4)! := by
      conv_lhs => rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ,
        show (n - 4) + 1 = n - 3 by omega]
    have hfac : ((n - 3)! : ℂ) = ((n - 3 : ℕ) : ℂ) * ((n - 4)! : ℂ) := by exact_mod_cast hfacN
    have hn3 : ((n - 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]; field_simp [hn3]

private lemma sub_three_val_lt_sub_two {n : ℕ} (hn : 4 ≤ n)
    (h : Perm.finTwoLastStabilizer n) : (h.1 ⟨n - 3, by omega⟩).1 < n - 2 := by
  have h2 := Perm.finTwoLastStabilizer_apply_sub_two (by omega) h.2
  have h1 := Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2
  have hne2 : (h.1 ⟨n - 3, by omega⟩).1 ≠ n - 2 := fun hc ↦ by
    have hv := congrArg Fin.val (h.1.injective ((Fin.ext hc).trans h2.symm))
    simp only at hv; omega
  have hne1 : (h.1 ⟨n - 3, by omega⟩).1 ≠ n - 1 := fun hc ↦ by
    have hv := congrArg Fin.val (h.1.injective ((Fin.ext hc).trans h1.symm))
    simp only at hv; omega
  have hlt := (h.1 ⟨n - 3, by omega⟩).isLt; omega

/-- Correctness of `algPrecomputeS`: for $n \ge 4$, $k \ge 2$, right-$S_{n-2}$-invariant $f$,
and any index tuple `Gidx` in which `6 : Fin 7` ($g_7$) occurs at most once, `algPrecomputeS`
computes `sPrecomp` exactly. -/
theorem algPrecomputeS_eq_sPrecomp_of_card_six_le_one {n : ℕ} (hn : 4 ≤ n) (k d : ℕ)
    (hk : 2 ≤ k) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gidx : Fin (k - 2) → Fin 7)
    (hsix : (Finset.univ.filter (fun l : Fin (k - 2) ↦ Gidx l = 6)).card ≤ 1)
    (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) :
    algPrecomputeS hn k d hk f Gidx J σ =
      sPrecomp k d hk f (fun l ↦ Perm.doubleCosetRep n hn (Gidx l)) J σ := by
  let Isub : Fin (k - 2) → Fin d := fun l ↦ J (Fin.castLE (by omega) l)
  rw [algPrecomputeS_apply, dpProdQ_apply, sPrecomp_def]
  let jOf (h : Perm.finTwoLastStabilizer n) : Fin (n - 2) :=
    ⟨(h.1 ⟨n - 3, by omega⟩).1, sub_three_val_lt_sub_two hn h⟩
  have hpart : (∑ h : Perm.finTwoLastStabilizer n,
      ∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l)) =
      ∑ j : Fin (n - 2),
        ∑ h ∈ (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
            (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩),
          ∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := jOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext h; simp [jOf, Fin.ext_iff]
  have hfib : ∀ j : Fin (n - 2),
      (∑ h ∈ (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
          (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩),
        ∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l)) =
        ((n - 3)! : ℂ) * ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j := by
    intro j
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsix with h0 | h1
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hconst : ∀ h ∈ (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
          (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩),
          (∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l)) =
            ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j := fun h hh ↦
        Finset.prod_congr rfl fun l _ ↦
          factor_eq_dpTermP_of_ne_six hn hf (Isub l) (h0 (Finset.mem_univ l)) σ j
            (Finset.mem_filter.mp hh).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_sub_three hn j,
        nsmul_eq_mul]
    · obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp h1
      have hl₀_mem : l₀ ∈ Finset.univ.filter (fun m : Fin (k - 2) ↦ Gidx m = 6) := by
        rw [hl₀]; exact Finset.mem_singleton_self l₀
      have hl₀6 : Gidx l₀ = 6 := (Finset.mem_filter.mp hl₀_mem).2
      have hne6 : ∀ l ∈ (Finset.univ : Finset (Fin (k - 2))).erase l₀, Gidx l ≠ 6 := by
        intro l hl heq
        have hmem : l ∈ Finset.univ.filter (fun m : Fin (k - 2) ↦ Gidx m = 6) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq⟩
        rw [hl₀, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hl).1 hmem
      have hprod : ∀ h ∈ (Finset.univ : Finset (Perm.finTwoLastStabilizer n)).filter
          (fun h ↦ h.1 ⟨n - 3, by omega⟩ = ⟨j.1, by omega⟩),
          (∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l)) =
            f (σ * h.1 * Perm.doubleCosetRep n hn 6) (Isub l₀) *
              ∏ l ∈ Finset.univ.erase l₀, dpTermP hn f (Isub l) (Gidx l) σ j := by
        intro h hh
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), hl₀6]; congr 1
        exact Finset.prod_congr rfl fun l hl ↦
          factor_eq_dpTermP_of_ne_six hn hf (Isub l) (hne6 l hl) σ j
            (Finset.mem_filter.mp hh).2
      rw [Finset.sum_congr rfl hprod, ← Finset.sum_mul,
        sum_fiber_finTwoLastStabilizer_eq_dpTermP hn hf (Isub l₀) 6 σ j, mul_assoc]
      congr 1; rw [← hl₀6]
      exact Finset.mul_prod_erase Finset.univ
        (fun l ↦ dpTermP hn f (Isub l) (Gidx l) σ j) (Finset.mem_univ l₀)
  change f σ (J ⟨k - 2, by omega⟩) * ((n - 2 : ℕ) : ℂ)⁻¹ *
      (∑ j : Fin (n - 2), ∏ l : Fin (k - 2), dpTermP hn f (Isub l) (Gidx l) σ j) =
    f σ (J ⟨k - 2, by omega⟩) * (Fintype.card (Perm.finTwoLastStabilizer n) : ℂ)⁻¹ *
      ∑ h : Perm.finTwoLastStabilizer n,
        ∏ l : Fin (k - 2), f (σ * h.1 * Perm.doubleCosetRep n hn (Gidx l)) (Isub l)
  rw [hpart, Finset.sum_congr rfl fun j _ ↦ hfib j, ← Finset.mul_sum,
    Perm.card_finTwoLastStabilizer n]
  have hfacN : (n - 2)! = (n - 2) * (n - 3)! := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ,
      show (n - 3) + 1 = n - 2 by omega]
  have hfac : ((n - 2)! : ℂ) = ((n - 2 : ℕ) : ℂ) * ((n - 3)! : ℂ) := by exact_mod_cast hfacN
  have hn2 : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf3 : ((n - 3)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]; field_simp [hn2, hf3]

/-- Correctness of `algPrecomputeS` on every unordered $(k - 2)$-element combination
$S \subseteq \mathrm{Fin}\,7$: since `S.1.orderEmbOfFin S.2` is injective, $g_7$ occurs at most
once and `algPrecomputeS` agrees with `sPrecomp` on `combDoubleCosetTuple`. -/
theorem algPrecomputeS_eq_sPrecomp_comb {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) (J : Fin (k - 1) → Fin d)
    (σ : Perm (Fin n)) :
    algPrecomputeS hn k d hk f (fun l ↦ S.1.orderEmbOfFin S.2 l) J σ =
      sPrecomp k d hk f (combDoubleCosetTuple hn k S) J σ := by
  have hsix : (Finset.univ.filter
      (fun l : Fin (k - 2) ↦ S.1.orderEmbOfFin S.2 l = 6)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro a b ha hb
    exact (S.1.orderEmbOfFin S.2).injective
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  rw [combDoubleCosetTuple_def]
  exact algPrecomputeS_eq_sPrecomp_of_card_six_le_one hn k d hk hf _ hsix J σ

end PrecomputationCorrectness

/-! ### Part 4: Outgoing-Sum Agreement on Symmetric Pair Functions and Graph Counterexamples -/

section SymmetricAgreementAndCounterexamples

/-- Outgoing partial sum $F^{\mathrm{out}}_i(v) = \sum_{u \ne v} f'_i(v, u)$ summing `pairEval`
over the second pair coordinate $u \ne v$ ($n \ge 4$). -/
noncomputable def dpSumFOut {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (v : Fin n) : ℂ :=
  ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i v u.1 u.2.symm

theorem dpSumFOut_def {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ) (i : Fin d) :
    dpSumFOut hn f i = fun v ↦
      ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i v u.1 u.2.symm := (rfl)

@[simp, grind =]
theorem dpSumFOut_apply {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (v : Fin n) :
    dpSumFOut hn f i v =
      ∑ u : {u : Fin n // u ≠ v}, pairEval (by omega) f i v u.1 u.2.symm := (rfl)

/-- Outgoing-sum formula $(n - 3)^{-1}(F^{\mathrm{out}}_i(\sigma(j)) - P_i(g_3, \sigma, j) -
P_i(g_6, \sigma, j))$ for the seventh double-coset term. -/
noncomputable def dpTermPSixPaper {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) : ℂ :=
  ((n - 3 : ℕ) : ℂ)⁻¹ *
    (dpSumFOut hn f i (σ ⟨j.1, by omega⟩) - dpTermP hn f i 2 σ j - dpTermP hn f i 5 σ j)

theorem dpTermPSixPaper_def {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) :
    dpTermPSixPaper hn f i = fun σ j ↦ ((n - 3 : ℕ) : ℂ)⁻¹ *
      (dpSumFOut hn f i (σ ⟨j.1, by omega⟩) - dpTermP hn f i 2 σ j -
        dpTermP hn f i 5 σ j) := (rfl)

@[simp, grind =]
theorem dpTermPSixPaper_apply {n d : ℕ} (hn : 4 ≤ n) (f : Perm (Fin n) → Fin d → ℂ)
    (i : Fin d) (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermPSixPaper hn f i σ j = ((n - 3 : ℕ) : ℂ)⁻¹ *
      (dpSumFOut hn f i (σ ⟨j.1, by omega⟩) - dpTermP hn f i 2 σ j -
        dpTermP hn f i 5 σ j) := (rfl)

/-- Variant of `dpProdQ` substituting `dpTermPSixPaper` whenever `Gidx l = 6`. -/
noncomputable def dpProdQPaper {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) (σ : Perm (Fin n)) : ℂ :=
  ∑ j : Fin (n - 2), ∏ l : Fin (k - 2),
    if Gidx l = 6 then dpTermPSixPaper hn f (Isub l) σ j
    else dpTermP hn f (Isub l) (Gidx l) σ j

theorem dpProdQPaper_def {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) :
    dpProdQPaper hn k d f Isub Gidx = fun σ ↦
      ∑ j : Fin (n - 2), ∏ l : Fin (k - 2),
        if Gidx l = 6 then dpTermPSixPaper hn f (Isub l) σ j
        else dpTermP hn f (Isub l) (Gidx l) σ j := (rfl)

@[simp, grind =]
theorem dpProdQPaper_apply {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (f : Perm (Fin n) → Fin d → ℂ)
    (Isub : Fin (k - 2) → Fin d) (Gidx : Fin (k - 2) → Fin 7) (σ : Perm (Fin n)) :
    dpProdQPaper hn k d f Isub Gidx σ =
      ∑ j : Fin (n - 2), ∏ l : Fin (k - 2),
        if Gidx l = 6 then dpTermPSixPaper hn f (Isub l) σ j
        else dpTermP hn f (Isub l) (Gidx l) σ j := (rfl)

/-- Whenever `pairEval` is symmetric in its two pair coordinates (as holds for undirected
graphs), `dpTermPSixPaper` equals `dpTermP hn f i 6` identically. -/
theorem dpTermP_six_eq_outgoing_of_symmetric {n d : ℕ} (hn : 4 ≤ n)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f) (i : Fin d)
    (hsym : ∀ (a b : Fin n) (hab : a ≠ b),
      pairEval (by omega) f i a b hab = pairEval (by omega) f i b a hab.symm)
    (σ : Perm (Fin n)) (j : Fin (n - 2)) :
    dpTermPSixPaper hn f i σ j = dpTermP hn f i 6 σ j := by
  let c₂ : Fin n := ⟨n - 2, by omega⟩; let c₁ : Fin n := ⟨n - 1, by omega⟩
  let jFin : Fin n := ⟨j.1, by omega⟩
  have hjc₂ : jFin ≠ c₂ := by simp [jFin, c₂, Fin.ext_iff]; omega
  have hjc₁ : jFin ≠ c₁ := by simp [jFin, c₁, Fin.ext_iff]; omega
  have hc₂₁ : c₂ ≠ c₁ := by simp [c₂, c₁, Fin.ext_iff]; omega
  have hF : dpSumFOut hn f i (σ jFin) = dpSumF hn f i (σ jFin) :=
    Finset.sum_congr rfl fun u _ ↦ hsym (σ jFin) u.1 u.2.symm
  have h24 : dpTermP hn f i 2 σ j = dpTermP hn f i 4 σ j := by
    rw [dpTermP_two, dpTermP_four]
    let τ₂ := σ * swap c₂ jFin; let τ₄ := σ * (swap jFin c₁ * swap jFin c₂)
    have hp₂ := (pairEval_apply_perm (by omega) hf i τ₂
      (perm_sub_two_ne_sub_one (by omega) τ₂)).symm
    have hp₄ := (pairEval_apply_perm (by omega) hf i τ₄
      (perm_sub_two_ne_sub_one (by omega) τ₄)).symm
    have hτ₂2 : τ₂ c₂ = σ jFin := by simp [τ₂, Perm.mul_apply, Equiv.swap_apply_left]
    have hτ₂1 : τ₂ c₁ = σ c₁ := by
      simp [τ₂, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc₂₁.symm hjc₁.symm]
    have hτ₄2 : τ₄ c₂ = σ c₁ := by
      simp [τ₄, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hτ₄1 : τ₄ c₁ = σ jFin := by
      simp [τ₄, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjc₁.symm hc₂₁.symm,
        Equiv.swap_apply_right]
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ₂2, hτ₂1] at hp₂
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ₄2, hτ₄1] at hp₄
    exact hp₂.trans ((hsym (σ jFin) (σ c₁) (fun h ↦ hjc₁ (σ.injective h))).trans hp₄.symm)
  have h53 : dpTermP hn f i 5 σ j = dpTermP hn f i 3 σ j := by
    rw [dpTermP_five, dpTermP_three]
    let τ₅ := σ * (swap jFin c₂ * swap jFin c₁); let τ₃ := σ * swap c₁ jFin
    have hp₅ := (pairEval_apply_perm (by omega) hf i τ₅
      (perm_sub_two_ne_sub_one (by omega) τ₅)).symm
    have hp₃ := (pairEval_apply_perm (by omega) hf i τ₃
      (perm_sub_two_ne_sub_one (by omega) τ₃)).symm
    have hτ₅2 : τ₅ c₂ = σ jFin := by
      simp [τ₅, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjc₂.symm hc₂₁,
        Equiv.swap_apply_right]
    have hτ₅1 : τ₅ c₁ = σ c₂ := by
      simp [τ₅, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hτ₃2 : τ₃ c₂ = σ c₂ := by
      simp [τ₃, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc₂₁ hjc₂.symm]
    have hτ₃1 : τ₃ c₁ = σ jFin := by simp [τ₃, Perm.mul_apply, Equiv.swap_apply_left]
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ₅2, hτ₅1] at hp₅
    simp only [show (⟨n - 2, by omega⟩ : Fin n) = c₂ from rfl,
      show (⟨n - 1, by omega⟩ : Fin n) = c₁ from rfl, hτ₃2, hτ₃1] at hp₃
    exact hp₅.trans ((hsym (σ jFin) (σ c₂) (fun h ↦ hjc₂ (σ.injective h))).trans hp₃.symm)
  rw [dpTermPSixPaper_apply, dpTermP_six, hF, h24, h53]; ring

/-- Specialization of `dpTermP_six_eq_outgoing_of_symmetric` to symmetric matrices (undirected
graphs). -/
theorem dpTermP_six_eq_outgoing_graphFunction_of_isSymm {n d : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (i : Fin d) (σ : Perm (Fin n))
    (j : Fin (n - 2)) :
    dpTermPSixPaper hn (fun g _ ↦ graphFunction (by omega) A g) i σ j =
      dpTermP hn (fun g _ ↦ graphFunction (by omega) A g) i 6 σ j := by
  refine dpTermP_six_eq_outgoing_of_symmetric hn
    (isRightTwoLastInvariant_pi_iff.mpr fun _ ↦
      isRightTwoLastInvariant_graphFunction (by omega) A) i (fun a b hab ↦ ?_) σ j
  rw [pairEval_graphFunction, pairEval_graphFunction, hA.apply]

/-- Counterexample on $n = 4, d = 1, k = 4$ showing that for a loopless $\{0, 1\}$ directed
graph $A$ and unordered combination $S = \{2, 6\}$ ($G_2 = (g_3, g_7)$), substituting the
outgoing formula `dpTermPSixPaper` for `dpTermP` at $r = 6$ disagrees with `sPrecomp`. -/
theorem exists_directed_graph_dpTermPSixPaper_ne_sPrecomp :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
      IsLoopless A ∧ (∀ u v : Fin 4, A u v = 0 ∨ A u v = 1) ∧
        let f : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A g
        let S : {S : Finset (Fin 7) // S.card = 2} := ⟨{2, 6}, by decide⟩
        let Gidx : Fin 2 → Fin 7 := fun l ↦ S.1.orderEmbOfFin S.2 l
        f 1 0 * ((4 - 2 : ℕ) : ℂ)⁻¹ * dpProdQPaper (by decide) 4 1 f (fun _ ↦ 0) Gidx 1 ≠
          sPrecomp 4 1 (by decide) f (combDoubleCosetTuple (by decide) 4 S) (fun _ ↦ 0) 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := fun u v ↦
    if (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0
  refine ⟨A, isLoopless_iff.mpr fun i ↦ by fin_cases i <;> simp [A],
    fun u v ↦ by dsimp only [A]; split_ifs <;> simp, ?_⟩
  dsimp only
  let f : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A g
  let S : {S : Finset (Fin 7) // S.card = 2} := ⟨{2, 6}, by decide⟩
  let Gidx : Fin 2 → Fin 7 := fun l ↦ S.1.orderEmbOfFin S.2 l
  change f 1 0 * ((4 - 2 : ℕ) : ℂ)⁻¹ * dpProdQPaper (by decide) 4 1 f (fun _ ↦ 0) Gidx 1 ≠
    sPrecomp 4 1 (by decide) f (combDoubleCosetTuple (by decide) 4 S) (fun _ ↦ 0) 1
  have hf_inv : IsRightTwoLastInvariant f :=
    isRightTwoLastInvariant_pi_iff.mpr fun _ ↦
      isRightTwoLastInvariant_graphFunction (by decide) A
  rw [← algPrecomputeS_eq_sPrecomp_comb (by decide) 4 1 (by decide) hf_inv S (fun _ ↦ 0) 1,
    algPrecomputeS_apply]
  have hm0 : Gidx 0 ∈ ({2, 6} : Finset (Fin 7)) := S.1.orderEmbOfFin_mem S.2 0
  have hm1 : Gidx 1 ∈ ({2, 6} : Finset (Fin 7)) := S.1.orderEmbOfFin_mem S.2 1
  have hlt : Gidx 0 < Gidx 1 :=
    (S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hG0 : Gidx 0 = 2 := by rcases hm0 with h | h <;> rcases hm1 with k | k <;> omega
  have hG1 : Gidx 1 = 6 := by rcases hm0 with h | h <;> rcases hm1 with k | k <;> omega
  have hOut : ∀ v : Fin 4, dpSumFOut (by decide) f 0 v = (∑ u : Fin 4, A u v) - A v v := by
    intro v; rw [dpSumFOut_apply, ← Finset.add_sum_erase _ (fun u ↦ A u v) (Finset.mem_univ v),
      add_sub_cancel_left, ← Finset.sum_coe_sort (Finset.univ.erase v)]
    exact Fintype.sum_equiv
      { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _
      (fun u : Finset.univ.erase v ↦ A u.1 v)
      fun u ↦ pairEval_graphFunction (by decide) A 0 v u.1 u.2.symm
  have hIn : ∀ v : Fin 4, dpSumF (by decide) f 0 v = (∑ u : Fin 4, A v u) - A v v := by
    intro v; rw [dpSumF_apply, ← Finset.add_sum_erase _ (fun u ↦ A v u) (Finset.mem_univ v),
      add_sub_cancel_left, ← Finset.sum_coe_sort (Finset.univ.erase v)]
    exact Fintype.sum_equiv
      { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _
      (fun u : Finset.univ.erase v ↦ A v u.1)
      fun u ↦ pairEval_graphFunction (by decide) A 0 u.1 v u.2
  have hQpaper : dpProdQPaper (by decide) 4 1 f (fun _ ↦ 0) Gidx 1 = 0 := by
    rw [dpProdQPaper_apply, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [hG0, hG1, show (2 : Fin 7) ≠ 6 by decide, ↓reduceIte, dpTermPSixPaper_apply,
      hOut, dpTermP_two, dpTermP_five, Fin.sum_univ_four]
    simp only [f, graphFunction_apply, Perm.one_apply, one_mul, Perm.mul_apply]
    have hs : ∀ x y z : Fin 4, swap x y z = if z = x then y else if z = y then x else z :=
      fun x y z ↦ Equiv.swap_apply_def x y z
    simp only [hs]; dsimp only [A]; norm_num
  have hQtrue : dpProdQ (by decide) 4 1 f (fun _ ↦ 0) Gidx 1 = 1 := by
    rw [dpProdQ_apply, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [hG0, hG1, dpTermP_two, dpTermP_six, dpTermP_three, dpTermP_four, hIn,
      Fin.sum_univ_four]
    simp only [f, graphFunction_apply, Perm.one_apply, one_mul, Perm.mul_apply]
    have hs : ∀ x y z : Fin 4, swap x y z = if z = x then y else if z = y then x else z :=
      fun x y z ↦ Equiv.swap_apply_def x y z
    simp only [hs]; dsimp only [A]; norm_num
  have hf1 : f 1 0 = 1 := by
    simp only [f, graphFunction_apply, Perm.one_apply]; dsimp only [A]; norm_num
  rw [hQpaper, hQtrue, hf1]; norm_num

/-- Counterexample on $n = 5, d = 1, k = 4$ showing that for a loopless $\{0, 1\}$ symmetric
(undirected) graph $A$ and repeated double-coset tuple `Gidx = ![6, 6]` ($G_2 = (g_7, g_7)$),
`algPrecomputeS` disagrees with `sPrecomp`. -/
theorem exists_repeated_six_algPrecomputeS_ne_sPrecomp :
    ∃ A : Matrix (Fin 5) (Fin 5) ℂ,
      IsLoopless A ∧ A.IsSymm ∧ (∀ u v : Fin 5, A u v = 0 ∨ A u v = 1) ∧
        let f : Perm (Fin 5) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A g
        algPrecomputeS (by decide) 4 1 (by decide) f ![6, 6] (fun _ ↦ 0) 1 ≠
          sPrecomp 4 1 (by decide) f (fun l ↦ Perm.doubleCosetRep 5 (by decide) (![6, 6] l))
            (fun _ ↦ 0) 1 := by
  let A : Matrix (Fin 5) (Fin 5) ℂ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 1 else 0
  have hloop : IsLoopless A := isLoopless_iff.mpr fun i ↦ by fin_cases i <;> simp [A]
  have hsym : A.IsSymm := Matrix.IsSymm.ext fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [A]
  have h01 : ∀ u v : Fin 5, A u v = 0 ∨ A u v = 1 := fun u v ↦ by
    dsimp only [A]; split_ifs <;> simp
  refine ⟨A, hloop, hsym, h01, ?_⟩; dsimp only
  let f : Perm (Fin 5) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A g
  change algPrecomputeS (by decide) 4 1 (by decide) f ![6, 6] (fun _ ↦ 0) 1 ≠
    sPrecomp 4 1 (by decide) f (fun l ↦ Perm.doubleCosetRep 5 (by decide) (![6, 6] l))
      (fun _ ↦ 0) 1
  have hf_inv : IsRightTwoLastInvariant f :=
    isRightTwoLastInvariant_pi_iff.mpr fun _ ↦
      isRightTwoLastInvariant_graphFunction (by decide) A
  have hf1 : f 1 0 = 1 := by
    simp only [f, graphFunction_apply, Perm.one_apply]; dsimp only [A]; norm_num
  have hP6 : ∀ j : Fin 3, dpTermP (by decide) f 0 6 1 j =
      ((2 : ℂ)⁻¹) * ∑ b : Fin 2,
        A ⟨j.1, by omega⟩ ⟨(((⟨j.1, by omega⟩ : Fin 3).succAbove b).1), by omega⟩ := by
    intro j
    have hd := dpSumF_sub_three_sub_four (by decide) hf_inv 0 1 j
    rw [dpTermP_six, hd]
    change (((5 - 3 : ℕ) : ℂ)⁻¹) * _ = _
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact pairEval_graphFunction (by decide) A 0
      ⟨(((⟨j.1, by omega⟩ : Fin 3).succAbove b).1), by omega⟩ ⟨j.1, by omega⟩ _
  have halg : algPrecomputeS (by decide) 4 1 (by decide) f ![6, 6] (fun _ ↦ 0) 1 =
      (6 : ℂ)⁻¹ := by
    rw [algPrecomputeS_apply, dpProdQ_apply, hf1, Fin.sum_univ_three, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hP6, Fin.sum_univ_two]
    dsimp only [A, Fin.succAbove]; norm_num
  have hs : sPrecomp 4 1 (by decide) f
      (fun l ↦ Perm.doubleCosetRep 5 (by decide) (![6, 6] l)) (fun _ ↦ 0) 1 = (3 : ℂ)⁻¹ := by
    rw [sPrecomp_def, hf1, Perm.card_finTwoLastStabilizer 5,
      ← Fintype.sum_equiv (Perm.finCastSuccTwoEquiv 5 (by decide)).toEquiv
        (fun τ : Perm (Fin 3) ↦ ∏ l : Fin 2,
          f (1 * (Perm.finCastSuccTwoEquiv 5 (by decide) τ).1 *
            Perm.doubleCosetRep 5 (by decide) (![6, 6] l)) 0)
        (fun h : Perm.finTwoLastStabilizer 5 ↦ ∏ l : Fin 2,
          f (1 * h.1 * Perm.doubleCosetRep 5 (by decide) (![6, 6] l)) 0)
        (fun _ ↦ rfl)]
    let bInd (τ : Perm (Fin 3)) : Bool :=
      ((τ 2 == 0) && (τ 1 == 1)) || ((τ 2 == 1) && (τ 1 == 0))
    have hA3 : ∀ u v : Fin 3,
        A ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * A ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ =
          if (((u == 0) && (v == 1)) || ((u == 1) && (v == 0))) = true then 1 else 0 :=
      fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [A]
    have hterm : ∀ τ : Perm (Fin 3),
        (∏ l : Fin 2, f (1 * (Perm.finCastSuccTwoEquiv 5 (by decide) τ).1 *
            Perm.doubleCosetRep 5 (by decide) (![6, 6] l)) 0) =
          if bInd τ then 1 else 0 := by
      intro τ; rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, f, graphFunction_apply,
        Perm.mul_apply, Perm.doubleCosetRep_six_apply_sub_one,
        Perm.doubleCosetRep_six_apply_sub_two, Perm.coe_finCastSuccTwoEquiv_apply]
      have h2 := Perm.finCastSuccTwoHom_apply_lt (n := 5) (by decide) τ 2
      have h1 := Perm.finCastSuccTwoHom_apply_lt (n := 5) (by decide) τ 1
      change A (Perm.finCastSuccTwoHom 5 (by decide) τ ⟨(2 : Fin 3).1, by omega⟩)
          (Perm.finCastSuccTwoHom 5 (by decide) τ ⟨(1 : Fin 3).1, by omega⟩) *
        A (Perm.finCastSuccTwoHom 5 (by decide) τ ⟨(2 : Fin 3).1, by omega⟩)
          (Perm.finCastSuccTwoHom 5 (by decide) τ ⟨(1 : Fin 3).1, by omega⟩) = _
      rw [h2, h1]; exact hA3 (τ 2) (τ 1)
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ]
    have hsum : (∑ τ : Perm (Fin 3), (if bInd τ = true then (1 : ℂ) else 0)) =
        ((∑ τ : Perm (Fin 3), if bInd τ = true then (1 : ℕ) else 0 : ℕ) : ℂ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      cases bInd τ <;> simp
    have hcnt : (∑ τ : Perm (Fin 3), if bInd τ = true then (1 : ℕ) else 0) = 2 := by decide
    rw [hsum, hcnt]; norm_num [Nat.factorial]
  rw [halg, hs]; norm_num

end SymmetricAgreementAndCounterexamples

end Papers.arxiv_2505_23609
