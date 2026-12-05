module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.ArtinFormalism

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Iwasawa Asymptotic Formula for Spanning Trees in Branched $\mathbb{Z}_p$-Towers (§6.1, §6.3, §6.4)

Formalizes the analytic results of Section 6 of Gambheera and Vallières (`arXiv:2508.07373v1`)
under standard Lean axioms on `TauCeti.SerreGraph`:

1. **§6.1**:
   - Theorem 6.2: $\mathrm{ord}_{u=1} h(u, \psi) = 0$ for all
     nontrivial $\psi \in \widehat{G}$ and $\mathrm{ord}_{u=1} h(u, \psi_0) = 1$ when $Y$ is
     connected and $\chi(Y) \ne 0$.
   - Corollary 6.3 & Equation `(6.4)`:
     $h_Y'(1) = h'(1, \psi_0) \prod_{\psi \ne \psi_0} h(1, \psi)$ and
     $-2 \chi(Y) \kappa(Y) = h'(1, \psi_0) \prod_{\psi \ne \psi_0} h(1, \psi)$.
2. **§6.3**:
   - Proposition 6.9: $\mathrm{ord}_p(h_{X_n}'(1, \psi_0)) = \lambda_0 n + \nu_0$
     with $\lambda_0 \in \mathbb{N}$ and $\nu_0 \in \mathbb{Z}$ for $n$ large.
   - Proposition 6.10: for $0 < j \le n_1$,
     $\mathrm{ord}_p(\prod_{\psi \in \widehat{\Gamma}_n^{(j)}} h_{X_n}(1, \psi)) =
     \lambda_j n + \nu_j$ with $\lambda_j = \varphi(p^j) |\{v \in V^{\mathrm{ram}} : k_v \ge j\}|$
     and $\nu_j \in \mathbb{Z}$ (proved via cyclotomic resultant integrality).
   - Proposition 6.11: asymptotic valuation
     $\mathrm{ord}_p(\prod_{j=n_1+1}^n \prod_{\psi \in \widehat{\Gamma}_n^{(j)}} h_{X_n}(1, \psi)) =
     \mu_{\mathrm{unr}} p^n + \lambda_{\mathrm{unr}} n + \nu_{\mathrm{unr}}$ with
     $\nu_{\mathrm{unr}} \in \mathbb{Z}$.
   - Main Theorem 6.12 & Remark 6.13: $\mathrm{ord}_p(\kappa(X_n)) = \mu p^n + \lambda n + \nu$ for
     $n$ large with $\mu, \lambda \in \mathbb{N}$, $\nu \in \mathbb{Z}$, and explicit invariant
     formulas.
3. **§6.4**:
   - Corollary 6.16 (`lambda0_eq`): $\lambda_0 = 0$ when $V^{\mathrm{ram}} = \varnothing$ and
     $\chi(X) \ne 0$, and $\lambda_0 = |V^{\mathrm{ram}}| - 1$ when
     $V^{\mathrm{ram}} \ne \varnothing$.

## Main declarations

- `order_of_vanishing`, `ess_pr`, `starting_pt`: Theorem 6.2, Corollary 6.3, and `(6.4)`.
- `tc_i`, `ram_i`, `unr_i`, `main`, `lambda_explicit`: Propositions 6.9–6.11, Theorem 6.12, and
  Remark 6.13.
- `tcRatPoly`, `lambda0_eq`, `lambda0_asymptotic_eq`: the rational derivative polynomial $Q_0$ and
  Corollary 6.16.

## Source correspondence

- §6.1: Theorem 6.2 (`order_of_vanishing`), Corollary 6.3 (`ess_pr`),
  Equation `(6.4)` (`starting_pt`).
- §6.3: Proposition 6.9 (`tc_i`), Proposition 6.10 (`ram_i`),
  Proposition 6.11 (`unr_i`), Theorem 6.12 (`main`, `that_one`), Remark 6.13 (`lambda_explicit`).
- §6.4: Corollary 6.16 (`lambda0_eq`, `lambda0_asymptotic_eq`).

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph

/-! ### §1. Vanishing Order at $u = 1$ and Equation `(6.4)` (§6.1) -/

section AbelianSpanningTrees

private lemma rootMultiplicity_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → R[X]) (x : R) (hprod : (∏ i ∈ s, f i) ≠ 0) :
    Polynomial.rootMultiplicity x (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.rootMultiplicity x (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod ⊢
    rw [Polynomial.rootMultiplicity_mul hprod, Finset.sum_insert ha,
      ih (fun hs0 ↦ hprod (by rw [hs0, mul_zero]))]

private lemma artinHChar_ne_zero {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) : artinHChar K G Y ψ ≠ 0 := by
  intro h0
  have hc := coeff_zero_artinHPoly K G Y (CharRep K ψ)
  rw [← artinHChar_def, h0, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc.symm

/-- Theorem 6.2: if `G` is a finite abelian group acting without
inversion and freely on directed edges of a finite connected Serre graph `Y` with $\chi(Y) \ne 0$,
then $\mathrm{ord}_{u=1} h(u, \psi) = 0$ for every nontrivial character $\psi \in \widehat{G}$ and
$\mathrm{ord}_{u=1} h(u, \psi_0) = 1$ for the trivial character $\psi_0 = 1$. -/
theorem order_of_vanishing (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Fintype Y.E]
    (hY : Y.Connected) (hχ : eulerChar Y ≠ 0) :
    (∀ ψ : DualChars K G, ψ ≠ 1 → Polynomial.rootMultiplicity 1 (artinHChar K G Y ψ) = 0) ∧
      Polynomial.rootMultiplicity 1 (artinHChar K G Y 1) = 1 := by
  classical
  have _ : Nonempty Y.V := (Y.connected_iff.mp hY).1
  let _ := Fintype.ofFinite Y.V
  let _ : DecidableEq Y.V := Classical.decEq Y.V
  let _ : Fintype (DualChars K G) := inferInstance
  obtain ⟨T₀⟩ := Y.exists_spanningTree hY
  have hκ : 0 < spanningTreeCount Y := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos Y.SpanningTree ⟨T₀⟩ _
  set H : Polynomial K := (iharaHPoly Y).map (Int.castRingHom K)
  have hH_root : H.IsRoot (1 : K) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map,
      show (1 : K) = Int.castRingHom K 1 by simp,
      Polynomial.eval₂_at_apply, eval_one_iharaHPoly Y, map_zero]
  have hH_deriv : (Polynomial.derivative H).eval (1 : K) ≠ 0 := by
    rw [show H = (iharaHPoly Y).map (Int.castRingHom K) from rfl, Polynomial.derivative_map,
      Polynomial.eval_map, show (1 : K) = Int.castRingHom K 1 by simp,
      Polynomial.eval₂_at_apply, hashimoto Y hY]
    simp only [eq_intCast, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hχ))
      (Nat.cast_ne_zero.mpr hκ.ne')
  have hH_ne : H ≠ 0 := fun hz ↦ by
    rw [hz, Polynomial.derivative_zero, Polynomial.eval_zero] at hH_deriv
    exact hH_deriv rfl
  have hH_mult : Polynomial.rootMultiplicity (1 : K) H = 1 := by
    have hd := Polynomial.derivative_rootMultiplicity_of_root hH_root
    have h0 : Polynomial.rootMultiplicity (1 : K) (Polynomial.derivative H) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (fun hr ↦ hH_deriv (Polynomial.IsRoot.def.mp hr))
    have hpos : 1 ≤ Polynomial.rootMultiplicity (1 : K) H :=
      (Polynomial.rootMultiplicity_pos hH_ne).mpr hH_root
    omega
  have hprod : H = ∏ ψ : DualChars K G, artinHChar K G Y ψ := prod_formula_th K G Y
  have hprod_ne : (∏ ψ : DualChars K G, artinHChar K G Y ψ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ψ _ ↦ artinHChar_ne_zero Y ψ
  have hsum : ∑ ψ : DualChars K G,
      Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y ψ) = 1 := by
    rw [← rootMultiplicity_finset_prod Finset.univ _ 1 hprod_ne, ← hprod, hH_mult]
  have h1 : 1 ≤ Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y 1) := order_of_van Y hY
  have hsum' : Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y 1) +
      ∑ ψ ∈ Finset.univ.erase (1 : DualChars K G),
        Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y ψ) = 1 := by
    rw [Finset.add_sum_erase Finset.univ
      (fun ψ : DualChars K G ↦ Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y ψ))
      (Finset.mem_univ (1 : DualChars K G))]
    exact hsum
  have hrest0 : ∑ ψ ∈ Finset.univ.erase (1 : DualChars K G),
      Polynomial.rootMultiplicity (1 : K) (artinHChar K G Y ψ) = 0 := by omega
  refine ⟨fun ψ hψ ↦ ?_, by omega⟩
  exact Finset.sum_eq_zero_iff.mp hrest0 ψ (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩)

/-- Corollary 6.3: if `G` is a finite abelian group acting without inversion
and freely on directed edges of a finite connected Serre graph `Y`, then
$h_Y'(1) = h'(1, \psi_0) \cdot \prod_{\psi \ne \psi_0} h(1, \psi)$ in $K$. -/
theorem ess_pr (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V]
    (hY : Y.Connected) :
    (((Polynomial.derivative (iharaHPoly Y)).eval 1 : ℤ) : K) =
      (Polynomial.derivative (artinHChar K G Y 1)).eval 1 *
        let _ := Classical.decEq (DualChars K G)
        ∏ ψ ∈ Finset.univ.erase (1 : DualChars K G), (artinHChar K G Y ψ).eval 1 := by
  classical
  have _ : Nonempty Y.V := (Y.connected_iff.mp hY).1
  have hderiv := congrArg (Polynomial.eval (1 : K) ∘ Polynomial.derivative)
    (prod_formula_th K G Y)
  simp only [Function.comp_apply, Polynomial.derivative_map, Polynomial.eval_map] at hderiv
  rw [show (1 : K) = Int.castRingHom K 1 by simp, Polynomial.eval₂_at_apply] at hderiv
  simp only [eq_intCast, Int.cast_one] at hderiv
  rw [hderiv, Polynomial.derivative_prod_finset,
    ← Polynomial.coe_evalRingHom, map_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DualChars K G))]
  have hrest : ∑ ψ ∈ Finset.univ.erase (1 : DualChars K G),
      Polynomial.evalRingHom (1 : K)
        ((∏ χ ∈ Finset.univ.erase ψ, artinHChar K G Y χ) *
          Polynomial.derivative (artinHChar K G Y ψ)) = 0 := by
    refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
    have h1mem : (1 : DualChars K G) ∈ Finset.univ.erase ψ :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hψ).1.symm, Finset.mem_univ _⟩
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero h1mem (eval_one_artinHChar_trivial_eq_zero Y), zero_mul]
  rw [hrest, add_zero]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
  rw [mul_comm]

/-- Equation `(6.4)`: for any finite connected Serre graph `Y` with
free-dart, inversion-free abelian action of `G`,
$-2 \chi(Y) \kappa(Y) = h'(1, \psi_0) \cdot \prod_{\psi \ne \psi_0} h(1, \psi)$ in $K$. -/
theorem starting_pt (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] [Fintype (DualChars K G)]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Fintype Y.E]
    (hY : Y.Connected) :
    (-2 : K) * (eulerChar Y : K) * (spanningTreeCount Y : K) =
      (Polynomial.derivative (artinHChar K G Y 1)).eval 1 *
        let _ := Classical.decEq (DualChars K G)
        ∏ ψ ∈ Finset.univ.erase (1 : DualChars K G), (artinHChar K G Y ψ).eval 1 := by
  classical
  let _ := Fintype.ofFinite Y.V
  let _ : DecidableEq Y.V := Classical.decEq Y.V
  have h := ess_pr K G Y hY
  rw [hashimoto Y hY] at h
  push_cast at h
  exact h

end AbelianSpanningTrees

/-! ### §2. Propositions 6.9–6.11, Main Theorem 6.12, Remark 6.13, and Corollary 6.16 -/

section BranchedZpTowerAnalysis

private lemma levelGraph_isNonzero_eulerChar_of_le {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    {n₂ n : ℕ} (h : n₂ ≤ n) (hConn₂ : (T.levelGraph n₂).Connected)
    (hneg : eulerChar (T.levelGraph n₂) < 0) :
    eulerChar (T.levelGraph n) ≠ 0 :=
  (eulerChar_levelGraph_neg_of_le T hX h hConn₂ hneg).ne

private lemma starting_pt_levelGraph {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Fintype X.E] (T : ZpVoltageTower p X) {n : ℕ}
    (hConn : (T.levelGraph n).Connected) :
    let _ := T.instFintypeLevelGraphE n
    (-2 : ℂ_[p]) * (eulerChar (T.levelGraph n) : ℂ_[p]) *
        (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
      (Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) 1)).eval 1 *
        let _ := Classical.decEq (DualChars ℂ_[p] (levelGroup p n))
        ∏ ψ ∈ Finset.univ.erase (1 : DualChars ℂ_[p] (levelGroup p n)),
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1 := by
  classical
  let _ := Fintype.ofFinite X.V
  let _ := T.instFintypeLevelGraphV n
  let _ := T.instFintypeLevelGraphE n
  let _ := instFintypeLevelGroup p n
  let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
  exact starting_pt ℂ_[p] (levelGroup p n) (T.levelGraph n) hConn

private lemma prod_starting_pt_ne_zero {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    {n₂ n : ℕ} (hn₂ : n₂ ≤ n) (hConn : ∀ m : ℕ, (T.levelGraph m).Connected)
    (hneg : eulerChar (T.levelGraph n₂) < 0) :
    (-2 : ℂ_[p]) * (eulerChar (T.levelGraph n) : ℂ_[p]) *
      (spanningTreeCount (T.levelGraph n) : ℂ_[p]) ≠ 0 := by
  let _ := Fintype.ofFinite X.V
  let _ := Fintype.ofFinite X.E
  let _ := T.instFintypeLevelGraphV n
  let _ := T.instFintypeLevelGraphE n
  obtain ⟨T₀⟩ := (T.levelGraph n).exists_spanningTree (hConn n)
  have hκ_pos : 0 < spanningTreeCount (T.levelGraph n) := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos (T.levelGraph n).SpanningTree ⟨T₀⟩ _
  have hχ_ne := levelGraph_isNonzero_eulerChar_of_le T hX hn₂ (hConn n₂) hneg
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hχ_ne))
    (Nat.cast_ne_zero.mpr hκ_pos.ne')

private lemma artinHChar_trivial_deriv_eval_one_ne_zero {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Fintype X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    {n₂ n : ℕ} (hn₂ : n₂ ≤ n) (hConn : ∀ m : ℕ, (T.levelGraph m).Connected)
    (hneg : eulerChar (T.levelGraph n₂) < 0) :
    let _ := T.instFintypeLevelGraphE n
    (Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) 1)).eval 1 ≠ 0 := by
  dsimp only
  intro h0
  have hsp := starting_pt_levelGraph T (hConn n)
  dsimp only at hsp
  rw [h0, zero_mul] at hsp
  exact prod_starting_pt_ne_zero T hX hn₂ hConn hneg hsp

private lemma artinHChar_nontrivial_eval_one_ne_zero {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Fintype X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    {n₂ n : ℕ} (hn₂ : n₂ ≤ n) (hConn : ∀ m : ℕ, (T.levelGraph m).Connected)
    (hneg : eulerChar (T.levelGraph n₂) < 0)
    {ψ : DualChars ℂ_[p] (levelGroup p n)} (hψ : ψ ≠ 1) :
    let _ := T.instFintypeLevelGraphE n
    (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1 ≠ 0 := by
  classical
  dsimp only
  let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
  intro h0
  have hsp := starting_pt_levelGraph T (hConn n)
  dsimp only at hsp
  have hmem : ψ ∈ Finset.univ.erase (1 : DualChars ℂ_[p] (levelGroup p n)) :=
    Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩
  have hprod0 : (∏ ψ' ∈ Finset.univ.erase (1 : DualChars ℂ_[p] (levelGroup p n)),
      (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ').eval 1) = 0 :=
    Finset.prod_eq_zero hmem h0
  rw [hprod0, mul_zero] at hsp
  exact prod_starting_pt_ne_zero T hX hn₂ hConn hneg hsp

/-- Vertex weighting polynomial $c_v(T) \in \mathbb{Q}[T]$ appearing in `tcRatPoly`:
$1$ when $v$ is unramified ($G_v = 1$) and $p^{-k_v} T$ when $v$ is ramified. -/
def tcCfun {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (v : X.V) : Polynomial ℚ := by
  classical
  exact if hv : T.𝒢 v = ⊥ then 1 else Polynomial.C ((p : ℚ)⁻¹ ^ T.ramExp v hv) * Polynomial.X

@[simp] theorem tcCfun_of_eq_bot {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) {v : X.V} (hv : T.𝒢 v = ⊥) : tcCfun T v = 1 := by
  classical
  unfold tcCfun; simp [hv]

@[simp] theorem tcCfun_of_ne_bot {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) {v : X.V} (hv : T.𝒢 v ≠ ⊥) :
    tcCfun T v = Polynomial.C ((p : ℚ)⁻¹ ^ T.ramExp v hv) * Polynomial.X := by
  classical
  unfold tcCfun; simp [hv]

/-- Rational derivative polynomial $Q_0(T) \in \mathbb{Q}[T]$ parameterizing
$h'_{X_n}(1, \psi_0) = Q_0(p^n)$ for $n \ge n_1$. -/
def tcRatPoly {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X) : Polynomial ℚ := by
  classical
  let R := Polynomial ℚ
  let Cpoly : Matrix X.V X.V R := Matrix.diagonal (tcCfun T)
  let A_R : Matrix X.V X.V R := (adjMatrix X ℚ).map Polynomial.C
  let D_R : Matrix X.V X.V R := (degMatrix X ℚ).map Polynomial.C
  let M_R : Matrix X.V X.V (Polynomial R) :=
    (1 : Matrix X.V X.V R[X]) - (A_R * Cpoly).map (fun c ↦ Polynomial.C c * Polynomial.X) +
      (D_R * Cpoly - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
  exact (Polynomial.derivative M_R.det).eval 1

/-- Specialization of `tcRatPoly T` at $p^n$ equals $h'_{X_n}(1, \psi_0)$ for $n \ge n_1$. -/
theorem tcRatPoly_map_eq_eval {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {n : ℕ} (hn : T.maxRamExp ≤ n) :
    (Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
      (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1 =
      ((tcRatPoly T).map (Rat.castHom ℂ_[p])).eval ((p : ℂ_[p]) ^ n) := by
  classical
  let ι : ℚ →+* ℂ_[p] := Rat.castHom ℂ_[p]
  let R := Polynomial ℚ
  let cfun : X.V → R := tcCfun T
  let Cpoly : Matrix X.V X.V R := Matrix.diagonal cfun
  let A_R : Matrix X.V X.V R := (adjMatrix X ℚ).map Polynomial.C
  let D_R : Matrix X.V X.V R := (degMatrix X ℚ).map Polynomial.C
  let M_R : Matrix X.V X.V (Polynomial R) :=
    (1 : Matrix X.V X.V R[X]) - (A_R * Cpoly).map (fun c ↦ Polynomial.C c * Polynomial.X) +
      (D_R * Cpoly - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
  let cfunn (n : ℕ) : X.V → ℂ_[p] := fun v ↦
    if hv : T.𝒢 v = ⊥ then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ (n - T.ramExp v hv)
  let ev : R →+* ℂ_[p] := Polynomial.eval₂RingHom ι ((p : ℂ_[p]) ^ n)
  have hev_C : ∀ v : X.V, ev (cfun v) = cfunn n v := fun v ↦ by
    dsimp only [cfun, cfunn, tcCfun]
    split_ifs with hv
    · simp [ev]
    · have hk : T.ramExp v hv ≤ n := (T.ramExp_le_maxRamExp v hv).trans hn
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      change Polynomial.eval₂RingHom ι ((p : ℂ_[p]) ^ n)
        (Polynomial.C ((p : ℚ)⁻¹ ^ T.ramExp v hv) * Polynomial.X) = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      simp only [ι, map_pow, map_inv₀, map_natCast, inv_pow]
      rw [← Nat.add_sub_cancel' hk, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hp_ne), one_mul, Nat.add_sub_cancel_left]
  have hmap_P : M_R.det.map ev =
      artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)) := by
    have hdet1 : artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)) =
        (1 - (adjMatrix X ℂ_[p] * Matrix.diagonal (cfunn n)).map
            (fun c ↦ Polynomial.C c * Polynomial.X) +
          (degMatrix X ℂ_[p] * Matrix.diagonal (cfunn n) - 1).map
            (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)).det := by
      let Rc : Matrix X.V X.V ℂ_[p] := Matrix.diagonal (cfunn n)
      let eQ := voltageOrbitEquiv X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n)
      let rep := voltageOrbitRep X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n)
      have hrep := quotient_mk_voltageOrbitRep X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n)
      let Y := voltageGraph X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n)
      let _ : Fintype (quotientGraph (levelGroup p n) Y).V := Fintype.ofEquiv X.V eQ.symm
      let _ : Finite (quotientGraph (levelGroup p n) Y).E := Quotient.finite _
      let _ := Fintype.ofFinite (quotientGraph (levelGroup p n) Y).E
      have hpoly := order_of_van_poly (K := ℂ_[p]) Y rep hrep
      dsimp only at hpoly ⊢
      change artinHChar ℂ_[p] (levelGroup p n) Y 1 = _
      rw [hpoly, ← Matrix.det_submatrix_equiv_self eQ.symm]; congr 1
      let eE : (quotientGraph (levelGroup p n) Y).E ≃ X.E :=
        { toFun := fun x ↦ Quotient.liftOn' x (fun d : VoltageDart X (levelGroup p n) ↦ d.edge)
            fun _ _ ⟨_, hh⟩ ↦ (VoltageDart.mk.inj hh).1.symm
          invFun := fun s ↦ Quotient.mk (MulAction.orbitRel (levelGroup p n) Y.E)
            (VoltageDart.mk s 1)
          left_inv := fun x ↦ Quotient.inductionOn' x fun ⟨s, σ⟩ ↦
            Quotient.sound ⟨σ⁻¹, VoltageDart.ext rfl (inv_mul_cancel σ)⟩
          right_inv := fun _ ↦ rfl }
      have heE_src (x : (quotientGraph (levelGroup p n) Y).E) :
          X.src (eE x) = eQ ((quotientGraph (levelGroup p n) Y).src x) :=
        Quotient.inductionOn' x fun ⟨s, σ⟩ ↦
          (voltageOrbitEquiv_mk X (T.levelSubgroup n) (T.levelVoltage n)
            (T.isVoltageAssignment_levelVoltage n)
            (VoltageVertex.mk (X.src s) (QuotientGroup.mk σ))).symm
      have heE_rev (x : (quotientGraph (levelGroup p n) Y).E) :
          X.rev (eE x) = eE ((quotientGraph (levelGroup p n) Y).rev x) :=
        Quotient.inductionOn' x fun _ ↦ rfl
      have heE_tgt (x : (quotientGraph (levelGroup p n) Y).E) :
          X.tgt (eE x) = eQ ((quotientGraph (levelGroup p n) Y).tgt x) := by
        rw [← X.src_rev, heE_rev, heE_src, SerreGraph.src_rev]
      have hAdj_sub :
          (adjMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p]).submatrix eQ.symm eQ.symm =
            adjMatrix X ℂ_[p] := by
        ext v₁ v₂; rw [Matrix.submatrix_apply, adjMatrix_apply, adjMatrix_apply]; congr 1
        refine Finset.card_bij (fun s _ ↦ eE s) ?_ (fun _ _ _ _ h ↦ eE.injective h) ?_
        · intro s hs; rw [Finset.mem_filter] at hs ⊢
          exact ⟨Finset.mem_univ _, by rw [heE_src, hs.2.1, eQ.apply_symm_apply],
            by rw [heE_tgt, hs.2.2, eQ.apply_symm_apply]⟩
        · intro s hs; refine ⟨eE.symm s, ?_, eE.apply_symm_apply s⟩
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨Finset.mem_univ _,
            eQ.injective (by rw [← heE_src, eE.apply_symm_apply, eQ.apply_symm_apply, hs.2.1]),
            eQ.injective (by rw [← heE_tgt, eE.apply_symm_apply, eQ.apply_symm_apply, hs.2.2])⟩
      have hDeg_sub :
          (degMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p]).submatrix eQ.symm eQ.symm =
            degMatrix X ℂ_[p] := by
        ext v₁ v₂; rw [Matrix.submatrix_apply]
        by_cases hv : v₁ = v₂
        · subst hv; simp only [degMatrix_apply_eq]; congr 1
          refine Nat.cast_inj.mpr (by
            rw [valency_def, valency_def]
            exact Nat.card_congr
              { toFun := fun s ↦ ⟨eE s.1, by rw [heE_src, s.2, eQ.apply_symm_apply]⟩
                invFun := fun s ↦ ⟨eE.symm s.1, eQ.injective (by
                  rw [← heE_src, eE.apply_symm_apply, eQ.apply_symm_apply, s.2])⟩
                left_inv := fun s ↦ Subtype.ext (eE.symm_apply_apply s.1)
                right_inv := fun s ↦ Subtype.ext (eE.apply_symm_apply s.1) })
        · rw [degMatrix_apply_ne _ _ hv, degMatrix_apply_ne _ _ (eQ.symm.injective.ne hv)]
      have hC_sub : (Matrix.diagonal fun v ↦
            (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p])).submatrix
          eQ.symm eQ.symm = Rc := by
        ext v₁ v₂; rw [Matrix.submatrix_apply]
        by_cases hv : v₁ = v₂
        · subst hv; dsimp only [rep, eQ, Rc, cfunn]
          simp only [Matrix.diagonal_apply_eq, voltageOrbitRep_symm, stabilizer_voltageBaseVertex]
          split_ifs with h0
          · rw [T.card_levelSubgroup_of_eq_bot n h0, Nat.cast_one]
          · rw [T.card_levelSubgroup_of_ne_bot h0 ((T.ramExp_le_maxRamExp v₁ h0).trans hn),
              Nat.cast_pow]
        · simp [Rc, Matrix.diagonal_apply_ne _ hv,
            Matrix.diagonal_apply_ne _ (eQ.symm.injective.ne hv)]
      ext v₁ v₂
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
      have hAC : (adjMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p] * Matrix.diagonal fun v ↦
            (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p]))
            (eQ.symm v₁) (eQ.symm v₂) = (adjMatrix X ℂ_[p] * Rc) v₁ v₂ := by
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
        have h1 := congrFun (congrFun hAdj_sub v₁) v₂
        have h2 := congrFun (congrFun hC_sub v₂) v₂
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, Rc] at h1 h2
        rw [h1, h2]
      have hDC : (degMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p] * Matrix.diagonal fun v ↦
            (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p]))
            (eQ.symm v₁) (eQ.symm v₂) = (degMatrix X ℂ_[p] * Rc) v₁ v₂ := by
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
        have h1 := congrFun (congrFun hDeg_sub v₁) v₂
        have h2 := congrFun (congrFun hC_sub v₂) v₂
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, Rc] at h1 h2
        rw [h1, h2]
      have h1_poly : (1 : Matrix (quotientGraph (levelGroup p n) Y).V _ (Polynomial ℂ_[p]))
            (eQ.symm v₁) (eQ.symm v₂) = (1 : Matrix X.V X.V (Polynomial ℂ_[p])) v₁ v₂ := by
        by_cases hv : v₁ = v₂
        · subst hv; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne (eQ.symm.injective.ne hv), Matrix.one_apply_ne hv]
      have h1_C : (1 : Matrix (quotientGraph (levelGroup p n) Y).V _ ℂ_[p])
            (eQ.symm v₁) (eQ.symm v₂) = (1 : Matrix X.V X.V ℂ_[p]) v₁ v₂ := by
        by_cases hv : v₁ = v₂
        · subst hv; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne (eQ.symm.injective.ne hv), Matrix.one_apply_ne hv]
      rw [hAC, hDC, h1_poly, h1_C]
    rw [hdet1, ← Polynomial.coe_mapRingHom, RingHom.map_det (Polynomial.mapRingHom ev)]
    symm; congr 1; ext v₁ v₂
    have hevA : ev ((A_R * Cpoly) v₁ v₂) =
        (adjMatrix X ℂ_[p] * Matrix.diagonal (cfunn n)) v₁ v₂ := by
      dsimp only [Cpoly]
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul,
        show A_R v₁ v₂ = Polynomial.C (adjMatrix X ℚ v₁ v₂) from rfl,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        show ι (adjMatrix X ℚ v₁ v₂) = adjMatrix X ℂ_[p] v₁ v₂ from by
          rw [← map_adjMatrix X ι, Matrix.map_apply]]
      exact congrArg (adjMatrix X ℂ_[p] v₁ v₂ * ·) (hev_C v₂)
    have hevD : ev ((D_R * Cpoly) v₁ v₂) =
        (degMatrix X ℂ_[p] * Matrix.diagonal (cfunn n)) v₁ v₂ := by
      dsimp only [Cpoly]
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul,
        show D_R v₁ v₂ = Polynomial.C (degMatrix X ℚ v₁ v₂) from rfl,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        show ι (degMatrix X ℚ v₁ v₂) = degMatrix X ℂ_[p] v₁ v₂ from by
          rw [← map_degMatrix X ι, Matrix.map_apply]]
      exact congrArg (degMatrix X ℂ_[p] v₁ v₂ * ·) (hev_C v₂)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply, Matrix.sub_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_sub]
    rw [hevA, hevD]
    by_cases hv : v₁ = v₂
    · subst hv; simp [ev, cfunn]
    · simp [hv, ev, cfunn]
  rw [← hmap_P, Polynomial.derivative_map, Polynomial.eval_map]
  have hhom := Polynomial.hom_eval₂ (Polynomial.derivative M_R.det) (RingHom.id R) ev 1
  simp only [Polynomial.eval₂_id, RingHom.comp_id, map_one] at hhom
  rw [← hhom, Polynomial.eval_map]
  change Polynomial.eval₂RingHom ι ((p : ℂ_[p]) ^ n) ((Polynomial.derivative M_R.det).eval 1) =
    (tcRatPoly T).eval₂ ι ((p : ℂ_[p]) ^ n)
  rfl

private lemma padicOrd_ratCast_of_ne_zero (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicOrd p (q : ℂ_[p]) = ↑((padicValRat p q : ℤ) : ℝ) := by
  have hmap : (q : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (q : ℚ_[p]) := (map_ratCast _ q).symm
  rw [hmap, padicOrd_ratPadic_of_ne_zero p (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast]

private lemma tc_i_of_tcRatPoly_ne_zero {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    (hQ₀_ne : tcRatPoly T ≠ 0) :
    ∃ (ν₀ : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      let _ := T.instFintypeLevelGraphE n
      padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) =
          ↑(((tcRatPoly T).natTrailingDegree : ℤ) * (n : ℤ) + ν₀ : ℝ) := by
  classical
  set Q₀ := tcRatPoly T
  let P₀ : Polynomial ℂ_[p] := Q₀.map (Rat.castHom ℂ_[p])
  have hP₀_ne : P₀ ≠ 0 := fun hm ↦ hQ₀_ne <|
    Polynomial.map_injective (Rat.castHom ℂ_[p]) Rat.cast_injective
      (hm.trans (Polynomial.map_zero _).symm)
  obtain ⟨N₁, hN₁⟩ := useful_r_t_padicComplex p hP₀_ne
  set lam₀ := Q₀.natTrailingDegree
  have htd : P₀.natTrailingDegree = lam₀ := by
    by_contra hne
    have hm1 : P₀.coeff P₀.natTrailingDegree = 0 := by
      have h1 : Q₀.coeff lam₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ₀_ne
      have h2 : P₀.coeff lam₀ ≠ 0 := by
        rw [Polynomial.coeff_map, Rat.coe_castHom]
        exact Rat.cast_ne_zero.mpr h1
      have hle : P₀.natTrailingDegree ≤ lam₀ := Polynomial.natTrailingDegree_le_of_ne_zero h2
      have hlt : P₀.natTrailingDegree < lam₀ := lt_of_le_of_ne hle hne
      have hq0 : Q₀.coeff P₀.natTrailingDegree = 0 :=
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
      rw [Polynomial.coeff_map, hq0, map_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP₀_ne hm1
  have hcoeff_ne : Q₀.coeff lam₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ₀_ne
  set ν₀ : ℤ := padicValRat p (Q₀.coeff lam₀)
  refine ⟨ν₀, max T.maxRamExp N₁, fun n hn ↦ ?_⟩
  dsimp only
  rw [tcRatPoly_map_eq_eval T ((le_max_left _ _).trans hn),
    (hN₁ n ((le_max_right _ _).trans hn)).2, htd]
  have hpc : P₀.coeff lam₀ = ((Q₀.coeff lam₀ : ℚ) : ℂ_[p]) := by
    simp [P₀, Polynomial.coeff_map]
  rw [hpc, padicOrd_ratCast_of_ne_zero p hcoeff_ne, ← WithTop.coe_add]
  simp only [ν₀]; push_cast; ring_nf

/-- Proposition 6.9: in a connected branched $\mathbb{Z}_p$-tower with
$\chi(X_{n_2}) < 0$ for some $n_2$, there exist $\lambda_0 \in \mathbb{N}$ and
$\nu_0 \in \mathbb{Z}$ such that
$\mathrm{ord}_p(h'_{X_n}(1, \psi_0)) = \lambda_0 n + \nu_0$ for all sufficiently large $n$. -/
theorem tc_i {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Fintype X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected)
    {n₂ : ℕ} (hneg : eulerChar (T.levelGraph n₂) < 0) :
    ∃ (lam₀ : ℕ) (ν₀ : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      let _ := T.instFintypeLevelGraphE n
      padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) =
          ↑((lam₀ : ℤ) * (n : ℤ) + ν₀ : ℝ) := by
  classical
  let _ := Fintype.ofFinite X.V
  have hQ₀_ne : tcRatPoly T ≠ 0 := by
    intro h0
    set n₀ := max T.maxRamExp n₂
    have hev := tcRatPoly_map_eq_eval T (n := n₀) (le_max_left _ _)
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at hev
    exact artinHChar_trivial_deriv_eval_one_ne_zero T hX (le_max_right _ _) hConn hneg hev
  obtain ⟨ν₀, N₀, hN₀⟩ := tc_i_of_tcRatPoly_ne_zero T hQ₀_ne
  exact ⟨(tcRatPoly T).natTrailingDegree, ν₀, N₀, hN₀⟩

/-- Auxiliary integral polynomial $\det(\widetilde{\mathbf{D}} - \widetilde{\mathbf{A}}(X))$ at
level $j$ entering the resultant $r_j$ in Proposition 6.10. -/
def ramAuxPoly {p : ℕ} [Fact p.Prime] (X : SerreGraph)
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X) (j : ℕ) : Polynomial ℤ := by
  classical
  let U := {v : X.V // T.𝒢 v = ⊥ ∨ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv}
  let D_U : Matrix U U (Polynomial ℤ) := Matrix.diagonal fun u ↦ Polynomial.C (valency X u.1 : ℤ)
  let A_U : Matrix U U (Polynomial ℤ) := Matrix.of fun u₁ u₂ ↦
    ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u₂.1 ∧ X.tgt s = u₁.1),
      Polynomial.X ^ (PadicInt.toZModPow j (T.α s)).val
  exact (D_U - A_U).det

/-- Number of ramified vertices `v ∈ V^{ram}` satisfying `k_v ≥ j`. -/
@[expose] def ramifiedGeCard {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Fintype X.V]
    (T : ZpVoltageTower p X) (j : ℕ) : ℕ := by
  classical
  exact (T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card

/-- Number of ramified vertices `v ∈ V^{ram}` satisfying `k_v ≥ j`, counted via attach. -/
private noncomputable def ramifiedAttachGeCard {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (j : ℕ) : ℕ :=
  (T.ramifiedFinset.attach.filter
    (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))).card

private lemma ramifiedAttachGeCard_eq {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Fintype X.V]
    (T : ZpVoltageTower p X) (j : ℕ) :
    ramifiedAttachGeCard T j = ramifiedGeCard T j := by
  classical
  unfold ramifiedAttachGeCard ramifiedGeCard
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ Finset.mem_filter.mpr
      ⟨v.2, (T.mem_ramifiedFinset v.1).mp v.2, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hv).2.2⟩, rfl⟩

/-- Proposition 6.10: for each $0 < j \le n_1$, there exist
$\lambda_j = \varphi(p^j) |\{v \in V^{\mathrm{ram}} : k_v \ge j\}| \in \mathbb{N}$ and
$\nu_j \in \mathbb{Z}$ such that
$\mathrm{ord}_p(\prod_{\psi \in \widehat{\Gamma}_n^{(j)}} h_{X_n}(1, \psi)) = \lambda_j n + \nu_j$
for all sufficiently large $n$. -/
theorem ram_i {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected)
    {n₂ : ℕ} (hneg : eulerChar (T.levelGraph n₂) < 0)
    {j : ℕ} (hj : 0 < j) (hj1 : j ≤ T.maxRamExp) :
    let lam_j : ℕ := Nat.totient (p ^ j) * ramifiedGeCard T j
    ∃ (ν_j : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      let _ := T.instFintypeLevelGraphE n
      padicOrd p (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
          ↑((lam_j : ℤ) * (n : ℤ) + ν_j : ℝ) := by
  classical
  dsimp only
  let lam_j : ℕ := Nat.totient (p ^ j) * ramifiedGeCard T j
  let K_exp : ℕ := ∑ v ∈ T.ramifiedFinset.attach.filter
    (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
    T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
  let Rj : Polynomial ℤ := ramAuxPoly X T j
  let r_j : ℤ := (Polynomial.cyclotomic (p ^ j) ℤ).resultant Rj
    (Polynomial.cyclotomic (p ^ j) ℤ).natDegree Rj.natDegree
  have hNeZ_pj : NeZero ((p ^ j : ℕ) : ℂ_[p]) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero j hp.out.ne_zero)⟩
  let _ : HasEnoughRootsOfUnity ℂ_[p] (p ^ j) := inferInstance
  have hprod_eval : (r_j : ℂ_[p]) =
      ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], Rj.eval₂ (Int.castRingHom ℂ_[p]) ζ := by
    let φ : ℤ →+* ℂ_[p] := Int.castRingHom ℂ_[p]
    have hcyc_deg : (Polynomial.cyclotomic (p ^ j) ℤ).natDegree =
        (Polynomial.cyclotomic (p ^ j) ℂ_[p]).natDegree := by
      rw [← Polynomial.map_cyclotomic (p ^ j) φ,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hres := Polynomial.resultant_map_map (Polynomial.cyclotomic (p ^ j) ℤ) Rj
      (Polynomial.cyclotomic (p ^ j) ℤ).natDegree Rj.natDegree φ
    rw [Polynomial.map_cyclotomic] at hres
    change φ r_j = _
    dsimp only [r_j]
    rw [← hres, hcyc_deg,
      Polynomial.resultant_eq_prod_eval _ _ Rj.natDegree Polynomial.natDegree_map_le
        (IsAlgClosed.splits _),
      (Polynomial.cyclotomic.monic (p ^ j) ℂ_[p]).leadingCoeff, one_pow, one_mul,
      Polynomial.cyclotomic.roots_eq_primitiveRoots_val]
    change ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], (Rj.map φ).eval ζ = _
    refine Finset.prod_congr rfl fun ζ _ ↦ ?_
    rw [Polynomial.eval_map]
  have hprod_eq : ∀ n ≥ T.maxRamExp,
      (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
      (r_j : ℂ_[p]) * (p : ℂ_[p])⁻¹ ^ (K_exp * Nat.totient (p ^ j)) *
        ((p : ℂ_[p]) ^ n) ^ lam_j := by
    intro n hn
    have hjn : j ≤ n := hj1.trans hn
    have hbij : (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
        ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
          (Rj.eval₂ (Int.castRingHom ℂ_[p]) ζ *
            (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
              (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
              (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)))) := by
      refine Finset.prod_bij (fun ψ _ ↦ (ψ (Multiplicative.ofAdd 1) : ℂ_[p]))
        (fun ψ hψ ↦ (mem_primitiveRoots (pow_pos hp.out.pos j)).mpr
          ((mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ))
        (fun ψ₁ _ ψ₂ _ heq ↦ MonoidHom.ext fun x ↦ Units.ext <| by
          change (ψ₁ x : ℂ_[p]) = (ψ₂ x : ℂ_[p])
          rw [levelChar_apply_eq_pow ψ₁ x, levelChar_apply_eq_pow ψ₂ x, heq])
        (fun ζ hζ ↦ by
          have hζp := (mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ
          exact ⟨mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp),
            mkLevelChar_mem_levelCharsOfOrder p hjn hζp, mkLevelChar_apply_one p n _⟩)
        fun ψ hψ ↦ ?_
      have hζp : IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) (p ^ j) :=
        (mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ
      have hψ_eq : mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp) = ψ :=
        MonoidHom.ext fun x ↦ Units.ext <| by
          change ((mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp)) x : ℂ_[p]) =
            (ψ x : ℂ_[p])
          rw [levelChar_apply_eq_pow (mkLevelChar p n _) x, mkLevelChar_apply_one,
            levelChar_apply_eq_pow ψ x]
      let U := {v : X.V // T.𝒢 v = ⊥ ∨ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv}
      have hdet_Rj : Rj.eval₂ (Int.castRingHom ℂ_[p]) (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) =
          (Matrix.diagonal (fun u : U ↦ (valency X u.1 : ℂ_[p])) - Matrix.of fun u₁ u₂ : U ↦
            ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u₂.1 ∧ X.tgt s = u₁.1),
              (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) ^ (PadicInt.toZModPow j (T.α s)).val).det := by
        rw [← Polynomial.coe_eval₂RingHom]
        dsimp only [Rj, ramAuxPoly]
        rw [RingHom.map_det (Polynomial.eval₂RingHom (Int.castRingHom ℂ_[p]) _)]
        congr 1; ext u₁ u₂
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
          Polynomial.coe_eval₂RingHom, map_sub]
        congr 1
        · by_cases hu : u₁ = u₂
          · subst hu; simp
          · simp [Matrix.diagonal_apply_ne _ hu]
        · rw [← Polynomial.coe_eval₂RingHom, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
      have hunr : ∀ v : X.V, T.levelSubgroup n v ≤ ψ.ker ↔
          (T.𝒢 v = ⊥ ∨ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv) := fun v ↦ by
        by_cases hv : T.𝒢 v = ⊥
        · simp [hv]
        · rw [levelSubgroup_le_ker_iff T hjn hψ hv]
          exact ⟨fun h ↦ Or.inr ⟨hv, h⟩, fun h ↦ h.elim (fun h0 ↦ absurd h0 hv) fun ⟨_, hk'⟩ ↦ hk'⟩
      let eU : U ≃ UnramifiedFor (T.levelSubgroup n) ψ :=
        { toFun := fun u ↦ ⟨u.1, (hunr u.1).mpr u.2⟩
          invFun := fun u ↦ ⟨u.1, (hunr u.1).mp u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let _ : Fintype (UnramifiedFor (T.levelSubgroup n) ψ) := Fintype.ofEquiv U eU
      have hev := eval_one_artinHChar_voltage ℂ_[p] X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n) ψ
      have hpj : (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) ^ p ^ j = 1 := hζp.pow_eq_one
      have hdet1 : (unramifiedVoltageDegMatrix ℂ_[p] X (T.levelSubgroup n) ψ -
          (unramifiedVoltageAdjMatrix ℂ_[p] X (T.levelSubgroup n) ψ
            (T.levelVoltage n)).map (charAlgHom ψ)).det =
          Rj.eval₂ (Int.castRingHom ℂ_[p]) (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) := by
        rw [hdet_Rj, ← Matrix.det_submatrix_equiv_self eU]; congr 1; ext u₁ u₂
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.map_apply,
          unramifiedVoltageDegMatrix_apply, unramifiedVoltageAdjMatrix_apply,
          voltageAdjMatrix_apply, map_sum, charAlgHom_single, one_mul, Matrix.of_apply]
        congr 1
        · by_cases hu : u₁ = u₂
          · subst hu
            simp only [Matrix.diagonal_apply_eq, degMatrix_apply_eq, valency_eq_card_outgoingDarts]
            rfl
          · simp [degMatrix_apply_ne _ _ (fun h ↦ hu (eU.injective (Subtype.ext h))),
              Matrix.diagonal_apply_ne _ hu]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [ZpVoltageTower.levelVoltage_def, levelChar_apply_eq_pow, toAdd_ofAdd]
          have hmod : (PadicInt.toZModPow n (T.α s)).val % p ^ j =
              (PadicInt.toZModPow j (T.α s)).val := by
            have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hjn) (ZMod (p ^ j)))
              (ZMod.natCast_zmod_val (PadicInt.toZModPow n (T.α s)))
            rw [map_natCast, ZMod.castHom_apply, PadicInt.cast_toZModPow j n hjn] at h1
            rw [← h1, ZMod.val_natCast]
          rw [← Nat.div_add_mod (PadicInt.toZModPow n (T.α s)).val (p ^ j), pow_add, pow_mul,
            hpj, one_pow, one_mul, hmod]
      have hdet2 : ((unramifiedVoltageNormMatrix ℂ_[p] X (T.levelSubgroup n) ψ).map
            (charAlgHom ψ)).det =
          (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
            (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
            (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) := by
        rw [det_unramifiedVoltageNormMatrix_map_charAlgHom,
          ← Fintype.prod_equiv eU (fun u ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p]))
            (fun u ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p])) (fun _ ↦ rfl),
          ← Fintype.prod_subtype_mul_prod_subtype (fun u : U ↦ T.𝒢 u.1 = ⊥)
            (fun u : U ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p]))]
        have h1_prod : (∏ u : {u : U // T.𝒢 u.1 = ⊥},
            (Nat.card (T.levelSubgroup n u.1.1) : ℂ_[p])) = 1 :=
          Finset.prod_eq_one fun u _ ↦ by rw [T.card_levelSubgroup_of_eq_bot n u.2, Nat.cast_one]
        rw [h1_prod, one_mul, ← Finset.prod_pow_eq_pow_sum]
        symm
        refine Finset.prod_bij
          (fun v hv ↦ (⟨⟨v.1, Or.inr ⟨(T.mem_ramifiedFinset v.1).mp v.2,
              (Finset.mem_filter.mp hv).2⟩⟩,
            (T.mem_ramifiedFinset v.1).mp v.2⟩ : {u : U // ¬ T.𝒢 u.1 = ⊥}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {u : U // ¬ T.𝒢 u.1 = ⊥} ↦ x.1.1) h))
          (fun u _ ↦ ⟨⟨u.1.1, (T.mem_ramifiedFinset u.1.1).mpr u.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              u.1.2.elim (fun h0 ↦ absurd h0 u.2) fun ⟨_, hj'⟩ ↦ hj'⟩,
            Subtype.ext (Subtype.ext rfl)⟩)
          fun v _ ↦ by
            have hv : T.𝒢 v.1 ≠ ⊥ := (T.mem_ramifiedFinset v.1).mp v.2
            rw [T.card_levelSubgroup_of_ne_bot hv ((T.ramExp_le_maxRamExp v.1 hv).trans hn),
              Nat.cast_pow]
      change (artinHChar ℂ_[p] (levelGroup p n)
        (voltageGraph X (T.levelSubgroup n) (T.levelVoltage n) _) ψ).eval 1 = _
      rw [hev, hdet1, hdet2]
    have hcard_prim : (primitiveRoots (p ^ j) ℂ_[p]).card = Nat.totient (p ^ j) := by
      obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ j)
      exact hζ₀.card_primitiveRoots
    have hcard_eq : (T.ramifiedFinset.attach.filter
          (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))).card =
        ramifiedGeCard T j := by
      simpa [ramifiedAttachGeCard] using ramifiedAttachGeCard_eq T j
    have hsum_exp : (∑ v ∈ T.ramifiedFinset.attach.filter
          (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
          (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) + K_exp =
        n * ramifiedGeCard T j := by
      dsimp only [K_exp]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ ↦
        Nat.sub_add_cancel ((T.ramExp_le_maxRamExp v.1 _).trans hn), Finset.sum_const,
        smul_eq_mul, mul_comm, hcard_eq]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpow_split : ((p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
          (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
          (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)))) ^ Nat.totient (p ^ j) =
        (p : ℂ_[p])⁻¹ ^ (K_exp * Nat.totient (p ^ j)) * ((p : ℂ_[p]) ^ n) ^ lam_j := by
      have h1 : (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
            (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
            (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) =
          (p : ℂ_[p])⁻¹ ^ K_exp * ((p : ℂ_[p]) ^ n) ^ ramifiedGeCard T j := by
        rw [← pow_mul, ← hsum_exp, pow_add, inv_pow, mul_left_comm,
          inv_mul_cancel₀ (pow_ne_zero _ hp_ne), mul_one]
      rw [h1, mul_pow, ← pow_mul, ← pow_mul]
      dsimp only [lam_j]
      rw [mul_comm (ramifiedGeCard T j)]
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, hcard_prim, ← hprod_eval, hpow_split,
      mul_assoc]
  have hr_ne : r_j ≠ 0 := by
    intro hr0
    set n₀ := max T.maxRamExp n₂
    have heq := hprod_eq n₀ (le_max_left _ _)
    rw [hr0, Int.cast_zero, zero_mul, zero_mul] at heq
    obtain ⟨ψ, hψ_mem, hψ_zero⟩ := Finset.prod_eq_zero_iff.mp heq
    have hψ_ne1 : ψ ≠ 1 := by
      intro h1; subst h1
      rw [mem_levelCharsOfOrder_iff, orderOf_one] at hψ_mem
      have hpg : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt hj.ne'
      omega
    exact artinHChar_nontrivial_eval_one_ne_zero T hX (le_max_right _ _) hConn hneg hψ_ne1 hψ_zero
  set ν_j : ℤ := (padicValInt p r_j : ℤ) - (K_exp * Nat.totient (p ^ j) : ℤ)
  refine ⟨ν_j, T.maxRamExp, fun n hn ↦ ?_⟩
  have hinv_p : padicOrd p (p : ℂ_[p])⁻¹ = ↑(-1 : ℝ) := by
    rw [padicOrd_eq_coe_iff]
    exact ⟨inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero), by simp⟩
  rw [hprod_eq n hn, padicOrd_mul, padicOrd_mul, padicOrd_intCast_of_ne_zero p hr_ne,
    padicOrd_pow, padicOrd_pow, padicOrd_pow, hinv_p, padicOrd_p]
  simp only [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
  rw [WithTop.coe_eq_coe]
  push_cast [lam_j, ν_j]; ring

/-- Proposition 6.11: if $X$ and all $X_n$ are connected and
$\chi(X_{n_2}) < 0$ for some $n_2$, then for $n$ large,
$\mathrm{ord}_p(\prod_{j = n_1 + 1}^n \prod_{\psi \in \widehat{\Gamma}_n^{(j)}} h_{X_n}(1, \psi)) =
\mu_{\mathrm{unr}} p^n + \lambda_{\mathrm{unr}} n + \nu_{\mathrm{unr}}$ with
$\nu_{\mathrm{unr}} \in \mathbb{Z}$. -/
theorem unr_i {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected)
    {n₂ : ℕ} (hneg : eulerChar (T.levelGraph n₂) < 0) :
    ∃ (ν_unr : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      padicOrd p (∏ j ∈ Finset.Icc (T.maxRamExp + 1) n,
        ∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
        ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries : ℤ) * (p ^ n : ℤ) +
          (TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries : ℤ) * (n : ℤ) +
          ν_unr : ℝ) := by
  classical
  have hg_ne : T.unramifiedPowerSeries ≠ 0 := T.unramifiedPowerSeries_ne_zero hX hConn
  have hne : ∀ j ≥ T.maxRamExp + 1, ∀ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
      evalAtRootSubOne p T.unramifiedPowerSeries ζ ≠ 0 := by
    intro j hj ζ hζ h0
    have hj_gt : T.maxRamExp < j := Nat.lt_of_succ_le hj
    set n := max j n₂
    have hjn : j ≤ n := le_max_left j n₂
    have hn₂ : n₂ ≤ n := le_max_right j n₂
    have hζp : IsPrimitiveRoot ζ (p ^ j) := (mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ
    let ψ := mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp)
    have hψ : ψ ∈ levelCharsOfOrder ℂ_[p] p n j := mkLevelChar_mem_levelCharsOfOrder p hjn hζp
    have hψ_ne1 : ψ ≠ 1 := by
      intro h1; rw [h1, mem_levelCharsOfOrder_iff, orderOf_one] at hψ
      have : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    have hev := unr_i_eval_eq T hj_gt hjn hψ
    rw [mkLevelChar_apply_one, h0] at hev
    exact artinHChar_nontrivial_eval_one_ne_zero T hX hn₂ hConn hneg hψ_ne1 hev
  obtain ⟨ν_unr, N₀, hN₀⟩ := useful_p_s_from p hg_ne (Nat.succ_pos T.maxRamExp) hne
  refine ⟨ν_unr, max (T.maxRamExp + 1) N₀, fun n hn ↦ ?_⟩
  have hprod_eq : (∏ j ∈ Finset.Icc (T.maxRamExp + 1) n,
      ∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
      ∏ j ∈ Finset.Icc (T.maxRamExp + 1) n,
        ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], evalAtRootSubOne p T.unramifiedPowerSeries ζ := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : T.maxRamExp < j := Nat.lt_of_succ_le (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    refine Finset.prod_bij (fun ψ _ ↦ (ψ (Multiplicative.ofAdd 1) : ℂ_[p]))
      (fun ψ hψ ↦ (mem_primitiveRoots (pow_pos hp.out.pos j)).mpr
        ((mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ))
      (fun ψ₁ _ ψ₂ _ heq ↦ MonoidHom.ext fun x ↦ Units.ext <| by
        change (ψ₁ x : ℂ_[p]) = (ψ₂ x : ℂ_[p])
        rw [levelChar_apply_eq_pow ψ₁ x, levelChar_apply_eq_pow ψ₂ x, heq])
      (fun ζ hζ ↦ by
        have hζp := (mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ
        exact ⟨mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp),
          mkLevelChar_mem_levelCharsOfOrder p hjn hζp, mkLevelChar_apply_one p n _⟩)
      fun ψ hψ ↦ unr_i_eval_eq T hj1 hjn hψ
  rw [hprod_eq, padicOrd_prod]
  simp_rw [padicOrd_prod]
  exact hN₀ n ((le_max_right _ _).trans hn)

/-- Remark 6.13 together with Theorem 6.12: in a connected branched $\mathbb{Z}_p$-tower with
$\chi(X_{n_2}) < 0$ for
some $n_2$, $\mu = \mu_{\mathrm{unr}}$ and
$\lambda = \lambda_0 + \sum_{j=1}^{n_1} \lambda_j + \lambda_{\mathrm{unr}} - \delta$ (where
$\delta = 1$ if $V^{\mathrm{ram}} = \varnothing \wedge \chi(X) \ne 0$, else $0$), and there exists
$\nu \in \mathbb{Z}$ such that $\mathrm{ord}_p(\kappa(X_n)) = \mu p^n + \lambda n + \nu$ for
all sufficiently large $n$. -/
theorem lambda_explicit {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected)
    {n₂ : ℕ} (hneg : eulerChar (T.levelGraph n₂) < 0) :
    let μ : ℕ := TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries
    let lam_unr : ℕ := TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries
    ∃ (lam₀ : ℕ) (lam_ram : ℕ → ℕ) (ν : ℤ) (N₀ : ℕ),
      (∃ (ν₀ : ℤ) (N_tc : ℕ), ∀ n ≥ N_tc,
        let _ := T.instFintypeLevelGraphE n
        padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
          (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) =
            ↑((lam₀ : ℤ) * (n : ℤ) + ν₀ : ℝ)) ∧
      (∀ j ∈ Finset.Icc 1 T.maxRamExp,
        lam_ram j = Nat.totient (p ^ j) * ramifiedGeCard T j) ∧
      (∀ n ≥ N₀,
        let lam : ℤ := (lam₀ : ℤ) + (∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) +
          (lam_unr : ℤ) - if T.ramifiedFinset = ∅ then 1 else 0
        (padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) =
          (μ : ℤ) * (p ^ n : ℤ) + lam * (n : ℤ) + ν ∧
        padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
          ↑((μ : ℤ) * (p ^ n : ℤ) + lam * (n : ℤ) + ν : ℝ)) := by
  classical
  have hnonz_unr : T.ramifiedFinset = ∅ → eulerChar X ≠ 0 := fun hemp hχ0 ↦ by
    have hχn := eulerChar_levelGraph_eq T hX (n := n₂) (by
      have hmax : T.maxRamExp = 0 := by
        rw [T.maxRamExp_def]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ by
          exfalso; exact Finset.notMem_empty v.1 (hemp ▸ v.2))
      omega)
    have hcard0 : T.ramifiedFinset.card = 0 := by rw [hemp, Finset.card_empty]
    have hsum0 : ∑ v ∈ T.ramifiedFinset.attach,
        (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by exfalso; exact Finset.notMem_empty v.1 (hemp ▸ v.2)
    rw [hcard0, Nat.cast_zero, sub_zero, hχ0, mul_zero, zero_add, hsum0] at hχn
    omega
  obtain ⟨c_ec, N_ec, h_ec⟩ := ec_i T hX hnonz_unr
  obtain ⟨lam₀, ν₀, N_tc, h_tc⟩ := tc_i T hX hConn hneg
  obtain ⟨ν_unr, N_unr, h_unr⟩ := unr_i T hX hConn hneg
  have hram_ex : ∀ j ∈ Finset.Icc 1 T.maxRamExp, ∃ ν_j : ℤ, ∃ N_j : ℕ, ∀ n ≥ N_j,
      let _ := T.instFintypeLevelGraphE n
      padicOrd p (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
        ↑(((Nat.totient (p ^ j) * ramifiedGeCard T j : ℕ) : ℤ) * (n : ℤ) + ν_j : ℝ) :=
    fun j hj ↦ ram_i T hX hConn hneg (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  choose ν_ram N_ram h_ram using hram_ex
  let lam_ram : ℕ → ℕ := fun j ↦ Nat.totient (p ^ j) * ramifiedGeCard T j
  let ν_ram_sum : ℤ := ∑ j ∈ (Finset.Icc 1 T.maxRamExp).attach, ν_ram j.1 j.2
  let N_ram_max : ℕ := (Finset.Icc 1 T.maxRamExp).attach.sup fun j ↦ N_ram j.1 j.2
  let N₀ : ℕ := max (max n₂ (T.maxRamExp + 1)) (max (max N_ec N_tc) (max N_unr N_ram_max))
  let ord2 : ℤ := if p = 2 then 1 else 0
  have hord_neg2 : padicOrd p (-2 : ℂ_[p]) = ↑(ord2 : ℝ) := by
    rw [padicOrd_neg, show (2 : ℂ_[p]) = ((2 : ℕ) : ℂ_[p]) by norm_num,
      padicOrd_natCast_of_ne_zero p (by norm_num), Nat.padicValNat_def]
    by_cases hp2 : p = 2
    · subst hp2
      have hm : multiplicity 2 2 = 1 := Nat.Prime.multiplicity_self
      simp [ord2, hm]
    · have hnot : ¬ p ∣ 2 := fun hd ↦ by
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · exact hp.out.ne_one h1
        · exact hp2 h2
      have hm : multiplicity p 2 = 0 := multiplicity_eq_zero_of_not_dvd hnot
      simp [ord2, hp2, hm]
  let ν_ec : ℤ := if T.ramifiedFinset.Nonempty then c_ec else (padicValInt p (eulerChar X) : ℤ)
  let ν : ℤ := ν₀ + ν_ram_sum + ν_unr - ord2 - ν_ec
  refine ⟨lam₀, lam_ram, ν, N₀, ⟨ν₀, N_tc, h_tc⟩, fun _ _ ↦ rfl, fun n hn ↦ ?_⟩
  have hn₂ : n₂ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hmax_lt : T.maxRamExp + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_ec : N_ec ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_tc : N_tc ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_unr : N_unr ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hsp := starting_pt_levelGraph T (hConn n)
  dsimp only at hsp
  let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
  have hsplit_chars : Finset.univ.erase (1 : DualChars ℂ_[p] (levelGroup p n)) =
      (Finset.Icc 1 T.maxRamExp).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) ∪
      (Finset.Icc (T.maxRamExp + 1) n).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) := by
    have huniv := biUnion_levelCharsOfOrder (K := ℂ_[p]) (p := p) n
    have hrng : Finset.range (n + 1) =
        insert 0 (Finset.Icc 1 T.maxRamExp ∪ Finset.Icc (T.maxRamExp + 1) n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hrng, Finset.biUnion_insert, Finset.union_biUnion, levelCharsOfOrder_zero] at huniv
    ext ψ; rw [← huniv, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hmem⟩ ↦ hmem.elim (fun h1 ↦ absurd h1 hne) id, fun hmem ↦ ⟨?_, Or.inr hmem⟩⟩
    intro h1; subst h1
    rcases Finset.mem_union.mp hmem with hmem | hmem <;> rw [Finset.mem_biUnion] at hmem <;>
      obtain ⟨j, hj, hmemj⟩ := hmem <;> rw [mem_levelCharsOfOrder_iff, orderOf_one] at hmemj
    · have := (Finset.mem_Icc.mp hj).1; have : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    · have := (Finset.mem_Icc.mp hj).1; have : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
  have hdisj_un : Disjoint
      ((Finset.Icc 1 T.maxRamExp).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j))
      ((Finset.Icc (T.maxRamExp + 1) n).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j)) := by
    rw [Finset.disjoint_biUnion_left]; intro j₁ hj₁
    rw [Finset.disjoint_biUnion_right]; intro j₂ hj₂
    have hne : j₁ ≠ j₂ := by
      simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    exact pairwiseDisjoint_levelCharsOfOrder n
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj₁; omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj₂; omega))) hne
  have hdisj1 : (Finset.Icc 1 T.maxRamExp : Set ℕ).PairwiseDisjoint
      (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) :=
    (pairwiseDisjoint_levelCharsOfOrder n).subset fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  have hdisj2 : (Finset.Icc (T.maxRamExp + 1) n : Set ℕ).PairwiseDisjoint
      (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) :=
    (pairwiseDisjoint_levelCharsOfOrder n).subset fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  rw [hsplit_chars, Finset.prod_union hdisj_un, Finset.prod_biUnion hdisj1,
    Finset.prod_biUnion hdisj2] at hsp
  have hord_sp := congrArg (padicOrd p) hsp
  have htc_n := h_tc n hn_tc; dsimp only at htc_n
  have hunr_n := h_unr n hn_unr
  rw [padicOrd_mul, padicOrd_mul, padicOrd_mul, padicOrd_mul, hord_neg2, htc_n,
    hunr_n, padicOrd_prod] at hord_sp
  have h_ec_val : padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) =
      ↑((if T.ramifiedFinset = ∅ then (n : ℤ) else 0) + ν_ec : ℝ) := by
    have he := h_ec n hn_ec
    by_cases hram : T.ramifiedFinset.Nonempty
    · have hnot : T.ramifiedFinset ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hram
      simp only [hram, hnot, ↓reduceIte, ν_ec] at he ⊢; simpa using he
    · have hemp : T.ramifiedFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hram
      have hχ0 := hnonz_unr hemp
      simp only [hemp, ↓reduceIte, ν_ec] at he ⊢
      rw [he, padicOrd_intCast_of_ne_zero p hχ0, ← WithTop.coe_natCast, ← WithTop.coe_add]
      congr 1
  have h_ram_sum_ord : (∑ j ∈ Finset.Icc 1 T.maxRamExp, padicOrd p
      (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1)) =
      ↑((∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) * (n : ℤ) + ν_ram_sum : ℝ) := by
    have h1 : (∑ j ∈ Finset.Icc 1 T.maxRamExp, padicOrd p
        (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1)) =
        ∑ j ∈ (Finset.Icc 1 T.maxRamExp).attach,
          ↑((lam_ram j.1 : ℤ) * (n : ℤ) + ν_ram j.1 j.2 : ℝ) := by
      rw [← Finset.sum_attach (Finset.Icc 1 T.maxRamExp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnj : N_ram j.1 j.2 ≤ n :=
        (Finset.le_sup (f := fun j : {x // x ∈ Finset.Icc 1 T.maxRamExp} ↦ N_ram j.1 j.2)
          (Finset.mem_attach _ j)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      have hrj := h_ram j.1 j.2 n hnj
      dsimp only at hrj
      exact hrj
    rw [h1, ← WithTop.coe_sum]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ν_ram_sum]
    push_cast
    rw [Finset.sum_attach (Finset.Icc 1 T.maxRamExp) (fun j ↦ (lam_ram j : ℝ))]
  obtain ⟨T₀⟩ := (T.levelGraph n).exists_spanningTree (hConn n)
  have hκ_pos : 0 < spanningTreeCount (T.levelGraph n) := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos (T.levelGraph n).SpanningTree ⟨T₀⟩ _
  have h_κ_val : padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
      ↑((padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) : ℝ) := by
    rw [padicOrd_natCast_of_ne_zero p hκ_pos.ne']; push_cast; rfl
  rw [h_ec_val, h_κ_val, h_ram_sum_ord, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at hord_sp
  have h_int : ((padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) : ℝ) =
      ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries : ℤ) * (p ^ n : ℤ) +
        ((lam₀ : ℤ) + (∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) +
          (TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries : ℤ) -
          if T.ramifiedFinset = ∅ then 1 else 0) * (n : ℤ) + ν : ℝ) := by
    have h1 : (ord2 : ℝ) + ((if T.ramifiedFinset = ∅ then (n : ℤ) else 0 : ℤ) + ν_ec : ℝ) +
        ((padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) : ℝ) =
        ((lam₀ : ℝ) * (n : ℝ) + (ν₀ : ℝ)) +
          (((∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℝ)) * (n : ℝ) + (ν_ram_sum : ℝ)) +
          ((TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries : ℝ) * ((p ^ n : ℤ) : ℝ) +
            (TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries : ℝ) * (n : ℝ) +
            (ν_unr : ℝ))) := by exact_mod_cast hord_sp
    have hsplit_ite : (if T.ramifiedFinset = ∅ then (n : ℝ) else 0) =
        (if T.ramifiedFinset = ∅ then (1 : ℝ) else 0) * (n : ℝ) := by
      split_ifs <;> ring
    dsimp only [ν]
    push_cast at h1 ⊢
    rw [hsplit_ite] at h1
    linarith [h1]
  have h_z : (padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) =
      (TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries : ℤ) * (p ^ n : ℤ) +
        ((lam₀ : ℤ) + (∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) +
          (TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries : ℤ) -
          if T.ramifiedFinset = ∅ then 1 else 0) * (n : ℤ) + ν := by
    exact_mod_cast h_int
  refine ⟨h_z, ?_⟩
  rw [h_κ_val, h_z]
  push_cast; rfl

/-- Main Theorem 6.12: for any connected branched
$\mathbb{Z}_p$-tower $(X_n)_{n \ge 0}$ with $\chi(X_{n_2}) < 0$ for some $n_2$, there exist
$\mu, \lambda \in \mathbb{N}$ and $\nu \in \mathbb{Z}$ such that
$\mathrm{ord}_p(\kappa(X_n)) = \mu p^n + \lambda n + \nu$ for all sufficiently large $n$. -/
theorem main {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected)
    {n₂ : ℕ} (hneg : eulerChar (T.levelGraph n₂) < 0) :
    ∃ (μ lam : ℕ) (ν : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      (padicValNat p (spanningTreeCount (T.levelGraph n)) : ℤ) =
        (μ : ℤ) * (p ^ n : ℤ) + (lam : ℤ) * (n : ℤ) + ν ∧
      padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
        ↑((μ : ℤ) * (p ^ n : ℤ) + (lam : ℤ) * (n : ℤ) + ν : ℝ) := by
  classical
  let _ := Fintype.ofFinite X.V
  let _ := Fintype.ofFinite X.E
  obtain ⟨lam₀, lam_ram, ν, N₀, _, hlam_ram, hmain⟩ := lambda_explicit T hX hConn hneg
  set lam_unr := TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries
  have hlam_nonneg : (0 : ℤ) ≤ (lam₀ : ℤ) +
      (∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) + (lam_unr : ℤ) -
      if T.ramifiedFinset = ∅ then 1 else 0 := by
    have hc0 : (0 : ℤ) ≤ (lam₀ : ℤ) := Int.natCast_nonneg _
    have hd0 : (0 : ℤ) ≤ ∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
    by_cases hemp : T.ramifiedFinset = ∅
    · simp only [hemp, ↓reduceIte]
      have hlam_unr_pos : 1 ≤ lam_unr := by
        have hconst : PowerSeries.constantCoeff T.unramifiedPowerSeries =
            (0 : ℤ_[p]) := by
          have hc : PowerSeries.constantCoeff T.unramifiedPowerSeries =
              (((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V) Subtype.val).det :
                ℤ_[p]) := by
            rw [ZpVoltageTower.unramifiedPowerSeries_def,
              RingHom.map_det (PowerSeries.constantCoeff (R := ℤ_[p])),
              ← eq_intCast (Int.castRingHom ℤ_[p]), RingHom.map_det (Int.castRingHom ℤ_[p])]
            congr 1; ext u u'
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
              ZpVoltageTower.unramifiedDegMatrix_def, ZpVoltageTower.unramifiedRhoAdjMatrix_apply,
              map_sub, map_sum, PowerSeries.binomialSeries_constantCoeff, Finset.sum_const,
              nsmul_eq_mul, mul_one, Matrix.submatrix_apply, laplacianMatrix_apply, adjMatrix_apply,
              eq_intCast, Int.cast_natCast]
            by_cases hu : u = u'
            · subst hu; simp
            · have hval : u.1 ≠ u'.1 := fun h ↦ hu (Subtype.ext h)
              simp [Matrix.diagonal_apply_ne _ hu, degMatrix_apply_ne _ _ hval]
          have hdet0 : ((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V)
              Subtype.val).det = 0 := by
            let eU : T.UnrV ≃ X.V :=
              { toFun := Subtype.val
                invFun := fun v ↦ ⟨v, (T.mem_unramifiedFinset v).mpr (by
                  by_contra hv
                  exact Finset.notMem_empty v (hemp ▸ (T.mem_ramifiedFinset v).mpr hv))⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Matrix.det_submatrix_equiv_self eU.symm]
            have hsub : ((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V)
                Subtype.val).submatrix eU.symm eU.symm = laplacianMatrix X ℤ := by
              ext v₁ v₂; rfl
            rw [hsub]
            have : Nonempty X.V := (X.connected_iff.mp hX).1
            exact det_laplacianMatrix_eq_zero X ℤ
          rw [hc, hdet0, Int.cast_zero]
        have hg_ne : T.unramifiedPowerSeries ≠ 0 := T.unramifiedPowerSeries_ne_zero hX hConn
        dsimp only [lam_unr]
        rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant]
        by_contra hlt
        have h0 : T.unramifiedPowerSeries.lambdaInvariant = 0 := by omega
        obtain ⟨m, R, _, hR_mu, hfac⟩ :=
          PowerSeries.exists_eq_C_pow_mul PadicInt.irreducible_p hg_ne
        have hR_lam : R.lambdaInvariant = 0 := by
          rw [hfac, PowerSeries.lambdaInvariant_C_mul (pow_ne_zero _ (NeZero.ne _))] at h0
          exact h0
        have hu : IsUnit (PowerSeries.constantCoeff R) := by
          have hv := R.addVal_coeff_lambdaInvariant
          rw [hR_lam, hR_mu, PowerSeries.coeff_zero_eq_constantCoeff,
            IsDiscreteValuationRing.addVal_eq_zero_iff] at hv
          exact hv
        have hcR0 : PowerSeries.constantCoeff R = 0 := by
          have hcm := congrArg PowerSeries.constantCoeff hfac
          rw [hconst, map_mul, PowerSeries.constantCoeff_C] at hcm
          have hp0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (NeZero.ne _)
          exact (mul_eq_zero.mp hcm.symm).resolve_left hp0
        exact hu.ne_zero hcR0
      omega
    · simp only [hemp, ↓reduceIte]
      omega
  lift ((lam₀ : ℤ) + (∑ j ∈ Finset.Icc 1 T.maxRamExp, (lam_ram j : ℤ)) +
      (lam_unr : ℤ) - if T.ramifiedFinset = ∅ then 1 else 0) to ℕ using hlam_nonneg with lam hlam_eq
  refine ⟨TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries, lam, ν, N₀, fun n hn ↦ ?_⟩
  have hm := hmain n hn
  exact hm

/-- Explicit Kirchhoff formula for `tcRatPoly T`:
$Q_0(T) = \kappa(X) \sum_{v \in V_X} (\mathrm{val}_X(v) c_v(T) - 2) \prod_{w \ne v} c_w(T)$. -/
theorem tcRatPoly_explicit {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) (hX : X.Connected) :
    tcRatPoly T = (spanningTreeCount X : Polynomial ℚ) *
      ∑ v : X.V, ((valency X v : Polynomial ℚ) * tcCfun T v - 2) *
        ∏ w ∈ Finset.univ.erase v, tcCfun T w := by
  classical
  let R := Polynomial ℚ
  let cfun : X.V → R := tcCfun T
  let Cpoly : Matrix X.V X.V R := Matrix.diagonal cfun
  let A_R : Matrix X.V X.V R := (adjMatrix X ℚ).map Polynomial.C
  let D_R : Matrix X.V X.V R := (degMatrix X ℚ).map Polynomial.C
  let M_R : Matrix X.V X.V (Polynomial R) :=
    (1 : Matrix X.V X.V R[X]) - (A_R * Cpoly).map (fun c ↦ Polynomial.C c * Polynomial.X) +
      (D_R * Cpoly - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
  have hjac : Polynomial.derivative M_R.det =
      Matrix.trace (M_R.adjugate * M_R.map Polynomial.derivative) :=
    derivation_det (Polynomial.derivative' : Derivation R R[X] R[X]) M_R
  have hM1 : (Polynomial.evalRingHom (1 : R)).mapMatrix M_R =
      (laplacianMatrix X R) * Cpoly := by
    apply Matrix.ext; intro u v
    by_cases huv : u = v
    · subst huv
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply_eq, map_add, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_sub, one_pow, mul_one,
        Cpoly, A_R, D_R, laplacianMatrix_apply, Matrix.mul_diagonal, degMatrix_apply_eq]
      simp only [adjMatrix_apply, map_natCast]
      ring
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply_ne huv, map_add, map_sub, map_zero,
        Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, one_pow, mul_one, Cpoly, A_R, D_R, laplacianMatrix_apply,
        Matrix.mul_diagonal, degMatrix_apply_ne _ _ huv]
      simp only [adjMatrix_apply, map_natCast, zero_mul, sub_zero, zero_sub,
        Polynomial.eval_zero, Polynomial.eval_C]
      ring
  have hM1' : (Polynomial.evalRingHom (1 : R)).mapMatrix (M_R.map Polynomial.derivative) =
      (laplacianMatrix X R) * Cpoly +
        Matrix.diagonal (fun v ↦ (valency X v : R) * cfun v - 2) := by
    apply Matrix.ext; intro u v
    by_cases huv : u = v
    · subst huv
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply_eq, map_add, map_sub, map_one,
        Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_pow, Nat.cast_ofNat,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, one_pow,
        Cpoly, A_R, D_R, laplacianMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
        degMatrix_apply_eq]
      simp only [adjMatrix_apply, map_natCast]
      ring
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply_ne huv, map_add, map_sub, map_zero,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, Polynomial.derivative_pow, Nat.cast_ofNat,
        Polynomial.coe_evalRingHom,
        Cpoly, A_R, D_R, laplacianMatrix_apply,
        Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ huv, degMatrix_apply_ne _ _ huv]
      simp only [adjMatrix_apply, map_natCast, zero_mul, sub_zero, add_zero, zero_sub,
        Polynomial.eval_neg, Polynomial.eval_C]
      ring
  have htr : (Polynomial.evalRingHom (1 : R))
      (Matrix.trace (M_R.adjugate * M_R.map Polynomial.derivative)) =
      Matrix.trace (((Polynomial.evalRingHom (1 : R)).mapMatrix M_R).adjugate *
        (Polynomial.evalRingHom (1 : R)).mapMatrix (M_R.map Polynomial.derivative)) := by
    rw [← RingHom.map_adjugate, ← map_mul ((Polynomial.evalRingHom (1 : R)).mapMatrix)]
    simp [Matrix.trace, Matrix.diag_apply]
  have _ : Nonempty X.V := (X.connected_iff.mp hX).1
  have hdet0 : ((laplacianMatrix X R) * Cpoly).det = 0 := by
    rw [Matrix.det_mul, det_laplacianMatrix_eq_zero X R, zero_mul]
  have htc : tcRatPoly T =
      Polynomial.evalRingHom (1 : R)
        (Matrix.trace (M_R.adjugate * M_R.map Polynomial.derivative)) := by
    rw [Polynomial.coe_evalRingHom, ← hjac, tcRatPoly]; congr 2
    let f (d : DecidableEq X.V) :=
      @Matrix.det X.V _ _ R[X] _
        ((@One.one (Matrix X.V X.V R[X]) (@Matrix.one X.V R[X] d _ _) -
          ((adjMatrix X ℚ).map Polynomial.C * Matrix.diagonal cfun).map
            (fun c ↦ Polynomial.C c * Polynomial.X)) +
          ((degMatrix X ℚ).map Polynomial.C * Matrix.diagonal cfun -
            @One.one (Matrix X.V X.V R) (@Matrix.one X.V R d _ _)).map
            (fun c ↦ Polynomial.C c * Polynomial.X ^ 2))
    exact congrArg f (Subsingleton.elim _ ‹DecidableEq X.V›)
  rw [htc]
  rw [htr, hM1, hM1', Matrix.mul_add, Matrix.adjugate_mul, hdet0, zero_smul, zero_add,
    Matrix.adjugate_mul_distrib, show Cpoly = Matrix.diagonal cfun from rfl,
    Matrix.adjugate_diagonal, Matrix.mul_assoc]
  have hL : ∀ u v : X.V, (laplacianMatrix X R).adjugate u v = (spanningTreeCount X : R) :=
    adjugate_laplacianMatrix_eq_spanningTreeCount X R
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hL,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Corollary 6.16 (`\label{lambda0_eq}`, polynomial form via Jacobi's derivative formula for
`Q₀`): under `hX` and `hnonz`, `tcRatPoly T ≠ 0` and its trailing degree is `0` if
$V^{\mathrm{ram}} = \varnothing$ and $|V^{\mathrm{ram}}| - 1$ if
$V^{\mathrm{ram}} \ne \varnothing$. -/
theorem lambda0_eq {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hnonz : T.ramifiedFinset = ∅ → eulerChar X ≠ 0) :
    tcRatPoly T ≠ 0 ∧
      (tcRatPoly T).natTrailingDegree =
        if T.ramifiedFinset = ∅ then 0 else T.ramifiedFinset.card - 1 := by
  classical
  obtain ⟨T₀⟩ := X.exists_spanningTree hX
  have hκ_pos : 0 < spanningTreeCount X := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos X.SpanningTree ⟨T₀⟩ _
  have hκ_ne : (spanningTreeCount X : Polynomial ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ_pos.ne'
  rw [tcRatPoly_explicit T hX]
  let cfun : X.V → Polynomial ℚ := tcCfun T
  change (↑(spanningTreeCount X) * ∑ v : X.V, (↑(valency X v) * cfun v - 2) *
      ∏ w ∈ Finset.univ.erase v, cfun w) ≠ 0 ∧
    (↑(spanningTreeCount X) * ∑ v : X.V, (↑(valency X v) * cfun v - 2) *
      ∏ w ∈ Finset.univ.erase v, cfun w).natTrailingDegree = _
  by_cases hemp : T.ramifiedFinset = ∅
  · simp only [hemp, ↓reduceIte]
    have hc1 : ∀ v : X.V, cfun v = 1 := fun v ↦ by
      have hv0 : T.𝒢 v = ⊥ := by
        by_contra hv; exact Finset.notMem_empty v (hemp ▸ (T.mem_ramifiedFinset v).mpr hv)
      simp [cfun, hv0]
    have hsum : (∑ v : X.V, ((valency X v : Polynomial ℚ) * cfun v - 2) *
        ∏ w ∈ Finset.univ.erase v, cfun w) = Polynomial.C (-2 * (eulerChar X : ℚ)) := by
      simp_rw [hc1, mul_one, Finset.prod_const_one, mul_one]
      have hz : (∑ v : X.V, ((valency X v : ℤ) - 2)) = -2 * eulerChar X := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_valency_eq_card_darts,
          ← two_mul_card_geomEdge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eul_form]
        push_cast; ring
      simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum, Int.cast_sub,
        Int.cast_natCast, map_sum, map_sub, map_natCast, map_ofNat] using
        congrArg (fun z : ℤ ↦ Polynomial.C (z : ℚ)) hz
    rw [hsum, ← map_natCast Polynomial.C, ← map_mul]
    have hq_ne : (spanningTreeCount X : ℚ) * (-2 * (eulerChar X : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hκ_pos.ne')
        (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (hnonz hemp)))
    exact ⟨Polynomial.C_ne_zero.mpr hq_ne, Polynomial.natTrailingDegree_C _⟩
  · simp only [hemp, ↓reduceIte]
    have hram_ne : T.ramifiedFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    set m := T.ramifiedFinset.card
    have hm_pos : 0 < m := hram_ne.card_pos
    let invP (v : X.V) : ℚ := if hv : T.𝒢 v = ⊥ then 1 else (p : ℚ)⁻¹ ^ T.ramExp v hv
    have hinvP_pos : ∀ v : X.V, 0 < invP v := fun v ↦ by
      dsimp only [invP]; split_ifs with hv
      · exact zero_lt_one
      · exact pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) _
    have hcfun_eq : ∀ v : X.V, cfun v =
        if v ∈ T.ramifiedFinset then Polynomial.C (invP v) * Polynomial.X else 1 := fun v ↦ by
      dsimp only [cfun, tcCfun, invP]; by_cases hv : T.𝒢 v = ⊥
      · simp [hv, (T.mem_ramifiedFinset v).not.mpr (not_not.mpr hv)]
      · simp [hv, (T.mem_ramifiedFinset v).mpr hv]
    have hprod_erase : ∀ v : X.V, (∏ w ∈ Finset.univ.erase v, cfun w) =
        Polynomial.C (∏ w ∈ (Finset.univ.erase v) ∩ T.ramifiedFinset, invP w) *
          Polynomial.X ^ ((Finset.univ.erase v) ∩ T.ramifiedFinset).card := fun v ↦ by
      have hsplit : Finset.univ.erase v = ((Finset.univ.erase v) ∩ T.ramifiedFinset) ∪
          ((Finset.univ.erase v) \ T.ramifiedFinset) := by ext w; simp; tauto
      have hdisj : Disjoint ((Finset.univ.erase v) ∩ T.ramifiedFinset)
          ((Finset.univ.erase v) \ T.ramifiedFinset) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hsplit, Finset.prod_union hdisj]
      have h1 : (∏ w ∈ (Finset.univ.erase v) \ T.ramifiedFinset, cfun w) = 1 :=
        Finset.prod_eq_one fun w hw ↦ by
          rw [hcfun_eq, ite_eq_right fun hm ↦ (Finset.mem_sdiff.mp hw).2 hm]
      have h2 : (∏ w ∈ (Finset.univ.erase v) ∩ T.ramifiedFinset, cfun w) =
          Polynomial.C (∏ w ∈ (Finset.univ.erase v) ∩ T.ramifiedFinset, invP w) *
            Polynomial.X ^ ((Finset.univ.erase v) ∩ T.ramifiedFinset).card := by
        have h2a : (∏ w ∈ (Finset.univ.erase v) ∩ T.ramifiedFinset, cfun w) =
            ∏ w ∈ (Finset.univ.erase v) ∩ T.ramifiedFinset,
              (Polynomial.C (invP w) * Polynomial.X) :=
          Finset.prod_congr rfl fun w hw ↦ by simp [hcfun_eq, (Finset.mem_inter.mp hw).2]
        rw [h2a, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
      rw [h1, mul_one, h2]
    have hterm_eq : ∀ v : X.V,
        ((valency X v : Polynomial ℚ) * cfun v - 2) * ∏ w ∈ Finset.univ.erase v, cfun w =
          (if v ∈ T.ramifiedFinset then
            Polynomial.C (-2 * ∏ w ∈ T.ramifiedFinset.erase v, invP w) * Polynomial.X ^ (m - 1)
          else 0) + Polynomial.C (if v ∈ T.ramifiedFinset then
            (valency X v : ℚ) * (∏ w ∈ T.ramifiedFinset, invP w)
          else ((valency X v : ℚ) - 2) * (∏ w ∈ T.ramifiedFinset, invP w)) *
            Polynomial.X ^ m := fun v ↦ by
      rw [hprod_erase v, hcfun_eq v]; by_cases hv : v ∈ T.ramifiedFinset
      · simp only [hv, ↓reduceIte]
        have hinter : (Finset.univ.erase v) ∩ T.ramifiedFinset = T.ramifiedFinset.erase v := by
          ext w; simp
        have hpow_m : Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ (m - 1) = Polynomial.X ^ m :=
          by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm_pos]
        rw [hinter, Finset.card_erase_of_mem hv, sub_mul, ← map_natCast Polynomial.C,
          ← Polynomial.C_ofNat, ← Finset.mul_prod_erase T.ramifiedFinset invP hv]
        simp only [map_mul, map_neg, map_ofNat]
        linear_combination (Polynomial.C (valency X v : ℚ) * Polynomial.C (invP v) *
          Polynomial.C (∏ w ∈ T.ramifiedFinset.erase v, invP w)) * hpow_m
      · simp only [hv, ↓reduceIte, mul_one, zero_add]
        have hinter : (Finset.univ.erase v) ∩ T.ramifiedFinset = T.ramifiedFinset := by
          ext w; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]
          exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨⟨fun hweq ↦ hv (hweq ▸ hw), trivial⟩, hw⟩⟩
        rw [hinter, show T.ramifiedFinset.card = m from rfl, ← map_natCast Polynomial.C,
          ← Polynomial.C_ofNat, ← map_sub Polynomial.C, ← mul_assoc, ← Polynomial.C_mul]
    let c_top : ℚ := ∑ v : X.V, if v ∈ T.ramifiedFinset then
        (valency X v : ℚ) * (∏ w ∈ T.ramifiedFinset, invP w)
      else ((valency X v : ℚ) - 2) * (∏ w ∈ T.ramifiedFinset, invP w)
    let c_low : ℚ := ∑ v ∈ T.ramifiedFinset, (-2 * ∏ w ∈ T.ramifiedFinset.erase v, invP w)
    have hsum_split : (∑ v : X.V, ((valency X v : Polynomial ℚ) * cfun v - 2) *
        ∏ w ∈ Finset.univ.erase v, cfun w) =
        Polynomial.X ^ (m - 1) * (Polynomial.C c_low + Polynomial.C c_top * Polynomial.X) := by
      rw [Finset.sum_congr rfl fun v _ ↦ hterm_eq v, Finset.sum_add_distrib]
      have hlow : (∑ v : X.V, if v ∈ T.ramifiedFinset then
          Polynomial.C (-2 * ∏ w ∈ T.ramifiedFinset.erase v, invP w) * Polynomial.X ^ (m - 1)
        else 0) = Polynomial.C c_low * Polynomial.X ^ (m - 1) := by
        rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ T.ramifiedFinset) = T.ramifiedFinset
          from by ext v; simp, ← Finset.sum_mul, ← map_sum]
      have htop : (∑ v : X.V, Polynomial.C (if v ∈ T.ramifiedFinset then
          (valency X v : ℚ) * (∏ w ∈ T.ramifiedFinset, invP w)
        else ((valency X v : ℚ) - 2) * (∏ w ∈ T.ramifiedFinset, invP w)) * Polynomial.X ^ m) =
          Polynomial.C c_top * Polynomial.X ^ m := by rw [← Finset.sum_mul, ← map_sum]
      rw [hlow, htop, show (Polynomial.X : Polynomial ℚ) ^ m = Polynomial.X ^ (m - 1) * Polynomial.X
        by rw [← pow_succ, Nat.sub_add_cancel hm_pos]]
      ring
    have hc_low_neg : c_low < 0 := Finset.sum_neg (fun v _ ↦
      mul_neg_of_neg_of_pos (by norm_num) (Finset.prod_pos fun w _ ↦ hinvP_pos w)) hram_ne
    have hlin_ne : Polynomial.C c_low + Polynomial.C c_top * Polynomial.X ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff 0) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_zero] at hc
      exact hc_low_neg.ne (by simpa using hc)
    have hlin_td : (Polynomial.C c_low + Polynomial.C c_top * Polynomial.X).natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hc_low_neg.ne]))
    have hCκ_td : (spanningTreeCount X : Polynomial ℚ).natTrailingDegree = 0 := by
      rw [← map_natCast Polynomial.C]; exact Polynomial.natTrailingDegree_C _
    rw [hsum_split]
    refine ⟨mul_ne_zero hκ_ne (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hlin_ne), ?_⟩
    rw [mul_left_comm, mul_comm (Polynomial.X ^ (m - 1)),
      Polynomial.natTrailingDegree_mul_X_pow (mul_ne_zero hκ_ne hlin_ne),
      Polynomial.natTrailingDegree_mul hκ_ne hlin_ne, hCκ_td, hlin_td, zero_add, zero_add]

/-- Corollary 6.16 (`\label{lambda0_eq}`, asymptotic form linking directly to Proposition 6.9
`tc_i`): under `hX` and `hnonz`, $\mathrm{ord}_p(h'_{X_n}(1, \psi_0)) = \lambda_0 n + \nu_0$ for
large $n$ with $\lambda_0 = 0$ if $V^{\mathrm{ram}} = \varnothing$ and
$\lambda_0 = |V^{\mathrm{ram}}| - 1$ if $V^{\mathrm{ram}} \ne \varnothing$, and any `lam`
satisfying the `tc_i` asymptotic equals this $\lambda_0$. -/
theorem lambda0_asymptotic_eq {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hnonz : T.ramifiedFinset = ∅ → eulerChar X ≠ 0) :
    let lam₀ := if T.ramifiedFinset = ∅ then 0 else T.ramifiedFinset.card - 1
    (∃ (ν₀ : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
      let _ := T.instFintypeLevelGraphE n
      padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) =
          ↑((lam₀ : ℤ) * (n : ℤ) + ν₀ : ℝ)) ∧
    (∀ (lam : ℕ) (ν : ℤ) (N : ℕ),
      (∀ n ≥ N,
        let _ := T.instFintypeLevelGraphE n
        padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
          (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) =
            ↑((lam : ℤ) * (n : ℤ) + ν : ℝ)) →
      lam = lam₀) := by
  dsimp only
  set L : ℕ := if T.ramifiedFinset = ∅ then 0 else T.ramifiedFinset.card - 1
  obtain ⟨hQ_ne, htd⟩ := lambda0_eq T hX hnonz
  change (tcRatPoly T).natTrailingDegree = L at htd
  obtain ⟨ν₀, N₀, hN₀⟩ := tc_i_of_tcRatPoly_ne_zero T hQ_ne
  rw [htd] at hN₀
  refine ⟨⟨ν₀, N₀, hN₀⟩, fun lam ν N hN ↦ ?_⟩
  set n := max N N₀
  have h1 := WithTop.coe_inj.mp ((hN n (le_max_left _ _)).symm.trans (hN₀ n (le_max_right _ _)))
  have h2 := WithTop.coe_inj.mp
    ((hN (n + 1) (Nat.le_succ_of_le (le_max_left _ _))).symm.trans
      (hN₀ (n + 1) (Nat.le_succ_of_le (le_max_right _ _))))
  have hdiff : ((lam : ℕ) : ℝ) = (L : ℝ) := by
    push_cast at h1 h2; linarith
  exact_mod_cast hdiff

end BranchedZpTowerAnalysis

end
end Papers.arxiv_2508_07373
