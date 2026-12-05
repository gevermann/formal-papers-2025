module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00717.GDSA

/-!
# Application of General Dynamic String-Averaging (GDSA) to Superiorization

Formalization of Section 5 (lines 1519–1820) of Kay Barshad and Yair Censor,
*"General Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
Superiorization"* (`arXiv:2507.00717`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_00717`:

- Constrained minimum sets and subgradient-step prefixes: `constrainedMinSet`,
  `constrainedMinSet_def`, `mem_constrainedMinSet_iff`, `constrainedMinSet_subset`, `supPrefix`,
  `supPrefix_def`, `supPrefix_zero`, `supPrefix_succ`, `supPrefix_of_le`, `supPrefix_self`,
  `norm_supPrefix_le`.
- Superiorized GDSA algorithm and existence: `IsSupGDSASeq`, `isSupGDSASeq_def`,
  `isSupGDSASeq_iff`, `isSupGDSASeq_step_eq`, `exists_isSupGDSASeq`.
- Weak and strong convergence via bounded perturbations resilience: `supGDSA_weak_conv`,
  `supGDSA_strong_conv`.
- Auxiliary subgradient separation and descent lemmas: `aux_lem_pos`, `aux_lem_inner_lt`,
  `aux_lem_descent`, `aux_lem`.
- Theorem of alternatives for strict Fejér monotonicity: `supGDSA_strict_fejer_alternatives`,
  `supGDSA_strict_fejer_alternatives_of_clusterOps`, `supGDSA_admissible_strong_alternatives`.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`, Section 5 (lines 1519–1820):

- Constrained minimum set $C_{\min}$ (lines 1566–1570): `constrainedMinSet`,
  `constrainedMinSet_def`, `mem_constrainedMinSet_iff`, `constrainedMinSet_subset`.
- Algorithm 5.1 (lines 1572–1595): `supPrefix`, `IsSupGDSASeq`, `exists_isSupGDSASeq`.
- Corollary 5.2 (lines 1617–1628): `supGDSA_weak_conv`, `supGDSA_strong_conv`.
- Lemma 5.3(i)–(iii) (lines 1637–1712): `aux_lem_pos`, `aux_lem_inner_lt`,
  `aux_lem_descent`, `aux_lem`.
- Theorem 5.4 (lines 1717–1788): `supGDSA_strict_fejer_alternatives`,
  `supGDSA_strict_fejer_alternatives_of_clusterOps`.
- Corollary 5.6 (lines 1797–1818): `supGDSA_admissible_strong_alternatives`.

Note on scope: `supGDSA_weak_conv`, `supGDSA_strong_conv`, `aux_lem`,
`supGDSA_strict_fejer_alternatives`, and `supGDSA_admissible_strong_alternatives` omit unused
global convexity on $\varphi$ (which is required only in `exists_isSupGDSASeq`).

## Formalization notes

In Theorem 5.4 (lines 1717–1788) and Remark 5.5 (lines 1791–1793), no admissibility or tail
fixed-point hypothesis is imposed on $\{T_{(\Omega_k, \omega_k)}\}_{k=0}^\infty$, yet the proof
assumes $y \in C$ via Corollary 5.2 and uses nonexpansiveness of
$(T_{(\Omega_k, \omega_k)})_{\lambda_k}$ relative to $z \in C_{\min} \subseteq C$ as though
$T_{(\Omega_k, \omega_k)}(z) = z$ for all large $k$. Without such a tail fixed-point inclusion,
the conclusion can fail when $T_{(\Omega_k, \omega_k)}$ departs from its cluster operators for
arbitrarily large $k$. To repair this discrepancy, `supGDSA_strict_fejer_alternatives` adds the
tail fixed-point inclusion
`∃ k₁, ∀ k ≥ k₁, clusterFixedSet U q Ω ω ⊆ Function.fixedPoints (gdsaOp U q Ω ω k)` (and
`supGDSA_strict_fejer_alternatives_of_clusterOps` derives it from
`∃ k₁, ∀ k ≥ k₁, gdsaOp U q Ω ω k ∈ clusterOps U q Ω ω`). Moreover, the source proof of Theorem
5.4 invokes Lemma 5.3 for a single $z \in C_{\min}$, yielding $z$-dependent radii and a
$z$-dependent threshold $k_0$; `supGDSA_strict_fejer_alternatives` obtains uniform subgradient
bounds across all $z \in C_{\min}$ directly on a neighborhood of the limit point $y_*$. Minor
typographical slips in the source include $\sum_{n=1}^p a_n < 2^{-1} r_1$ for
$\sum_{n=1}^p \alpha_n < 2^{-1} r_1$ (lines 1654 and 1693) and $v_n$ for $v^n$ (line 1781).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2507_00717

/-! ### Constrained Minimum Sets and Perturbation Prefixes -/

section ConstrainedMinAndPrefix

/-- The constrained minimum set $C_{\min} := \mathrm{Argmin}\{\varphi(x) \mid x \in C\}$ of an
objective function $\varphi : H \to \mathbb{R}$ over a subset $C \subseteq H$. -/
def constrainedMinSet {H : Type*} (C : Set H) (φ : H → ℝ) : Set H :=
  {x ∈ C | ∀ y ∈ C, φ x ≤ φ y}

/-- Definitional equality for `constrainedMinSet`. -/
theorem constrainedMinSet_def {H : Type*} (C : Set H) (φ : H → ℝ) :
    constrainedMinSet C φ = {x ∈ C | ∀ y ∈ C, φ x ≤ φ y} :=
  rfl

/-- Membership characterization for `constrainedMinSet`. -/
@[simp, grind =]
theorem mem_constrainedMinSet_iff {H : Type*} {C : Set H} {φ : H → ℝ} {x : H} :
    x ∈ constrainedMinSet C φ ↔ x ∈ C ∧ ∀ y ∈ C, φ x ≤ φ y :=
  Iff.rfl

/-- Every point of `constrainedMinSet C φ` belongs to `C`. -/
theorem constrainedMinSet_subset {H : Type*} (C : Set H) (φ : H → ℝ) :
    constrainedMinSet C φ ⊆ C :=
  fun _ hx ↦ hx.1

private lemma sum_ite_lt_succ {G : Type*} [AddCommMonoid G] {N : ℕ} (f : Fin N → G)
    {m : ℕ} (hm : m < N) :
    (∑ i : Fin N, if i.1 < m + 1 then f i else 0) =
      (∑ i : Fin N, if i.1 < m then f i else 0) + f ⟨m, hm⟩ := by
  classical
  let idx : Fin N := ⟨m, hm⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
  have hhead : (if idx.1 < m + 1 then f idx else 0) =
      (if idx.1 < m then f idx else 0) + f idx := by
    simp [idx]
  have htail : ∑ i ∈ Finset.univ.erase idx, (if i.1 < m + 1 then f i else 0) =
      ∑ i ∈ Finset.univ.erase idx, (if i.1 < m then f i else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
    have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
    simp only [hiff]
  rw [hhead, htail, add_right_comm]

/-- Partial perturbation sum $\sum_{i < m} \beta_i v_i$ for a finite inner loop of length `N`. -/
def supPrefix {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) (m : ℕ) : H :=
  ∑ i : Fin N, if i.1 < m then β i • v i else 0

/-- Definitional equality for `supPrefix`. -/
theorem supPrefix_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) (m : ℕ) :
    supPrefix β v m = ∑ i : Fin N, if i.1 < m then β i • v i else 0 :=
  rfl

/-- At `m = 0`, the partial perturbation sum `supPrefix β v 0` vanishes. -/
@[simp]
theorem supPrefix_zero {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) :
    supPrefix β v 0 = 0 := by
  simp [supPrefix_def]

/-- Recursive step for `supPrefix` when `m < N`. -/
theorem supPrefix_succ {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) {m : ℕ} (hm : m < N) :
    supPrefix β v (m + 1) = supPrefix β v m + β ⟨m, hm⟩ • v ⟨m, hm⟩ :=
  sum_ite_lt_succ (fun i ↦ β i • v i) hm

/-- When `N ≤ m`, `supPrefix β v m` equals the full perturbation sum. -/
theorem supPrefix_of_le {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) {m : ℕ} (hm : N ≤ m) :
    supPrefix β v m = ∑ i : Fin N, β i • v i := by
  rw [supPrefix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : i.1 < m := lt_of_lt_of_le i.2 hm
  simp only [hlt, ↓reduceIte]

/-- At `m = N`, `supPrefix β v N` equals the full perturbation sum. -/
@[simp]
theorem supPrefix_self {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) :
    supPrefix β v N = ∑ i : Fin N, β i • v i :=
  supPrefix_of_le β v le_rfl

/-- Triangle-inequality norm bound on `supPrefix β v m`. -/
theorem norm_supPrefix_le {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) (m : ℕ) :
    ‖supPrefix β v m‖ ≤ ∑ i : Fin N, if i.1 < m then |β i| * ‖v i‖ else 0 := by
  rw [supPrefix_def]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
  · exact norm_zero

private lemma norm_supPrefix_le_sum {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {β : Fin N → ℝ} {v : Fin N → H} (hβ : ∀ i, 0 ≤ β i)
    (hv : ∀ i, ‖v i‖ ≤ 1) (m : ℕ) :
    ‖supPrefix β v m‖ ≤ ∑ i : Fin N, β i := by
  refine (norm_supPrefix_le β v m).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · rw [abs_of_nonneg (hβ i)]
    exact mul_le_of_le_one_right (hβ i) (hv i)
  · exact hβ i

private lemma supPrefix_neg {H : Type*} [AddCommGroup H] [Module ℝ H] {N : ℕ}
    (β : Fin N → ℝ) (v : Fin N → H) (m : ℕ) :
    supPrefix β (fun i ↦ -v i) m = -supPrefix β v m := by
  rw [supPrefix_def, supPrefix_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [smul_neg]

end ConstrainedMinAndPrefix

/-! ### The Superiorized GDSA Algorithm and Basic Convergence -/

section SuperiorizedGDSA

/-- A sequence $y : \mathbb{N} \to H$ is generated by the superiorized version of the GDSA
algorithm with objective function $\varphi : H \to \mathbb{R}$, inner step counts $N_k$,
perturbation step sizes $\beta_{k,n}$, and relaxation parameters $\lambda_k$ if there exist
subgradient selections $s^{k,n} \in \partial \varphi(y^k + \sum_{i < n} \beta_{k,i} v^{k,i})$
and normalized descent directions $v^{k,n}$ satisfying the two-stage update
$y^{k+1} = (T_{(\Omega_k, \omega_k)})_{\lambda_k}(y^k + \sum_{n} \beta_{k,n} v^{k,n})$. -/
def IsSupGDSASeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (φ : H → ℝ) (N : ℕ → ℕ)
    (β : ∀ k, Fin (N k) → ℝ) (lam : ℕ → ℝ) (y : ℕ → H) : Prop :=
  ∃ (s : ∀ k, Fin (N k) → H) (v : ∀ k, Fin (N k) → H),
    (∀ k (n : Fin (N k)),
      s k n ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1) ∧
      v k n = @ite H ((0 : H) ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1))
        (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n))) ∧
    ∀ k : ℕ, y (k + 1) =
      krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (y k + ∑ n : Fin (N k), β k n • v k n)

/-- Definitional equality for `IsSupGDSASeq`. -/
theorem isSupGDSASeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (φ : H → ℝ) (N : ℕ → ℕ)
    (β : ∀ k, Fin (N k) → ℝ) (lam : ℕ → ℝ) (y : ℕ → H) :
    IsSupGDSASeq U q Ω ω φ N β lam y =
      (∃ (s : ∀ k, Fin (N k) → H) (v : ∀ k, Fin (N k) → H),
        (∀ k (n : Fin (N k)),
          s k n ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1) ∧
          v k n = @ite H
            ((0 : H) ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1))
            (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n))) ∧
        ∀ k : ℕ, y (k + 1) =
          krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (y k + ∑ n : Fin (N k), β k n • v k n)) :=
  rfl

/-- Characterization of `IsSupGDSASeq`. -/
@[simp, grind =]
theorem isSupGDSASeq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {φ : H → ℝ} {N : ℕ → ℕ}
    {β : ∀ k, Fin (N k) → ℝ} {lam : ℕ → ℝ} {y : ℕ → H} :
    IsSupGDSASeq U q Ω ω φ N β lam y ↔
      ∃ (s : ∀ k, Fin (N k) → H) (v : ∀ k, Fin (N k) → H),
        (∀ k (n : Fin (N k)),
          s k n ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1) ∧
          v k n = @ite H
            ((0 : H) ∈ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1))
            (Classical.propDecidable _) 0 (-(‖s k n‖⁻¹ • s k n))) ∧
        ∀ k : ℕ, y (k + 1) =
          krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (y k + ∑ n : Fin (N k), β k n • v k n) :=
  Iff.rfl

/-- Algebraic equivalence between the expanded superiorized GDSA step recurrence and the
Krasnoselskii relaxation form used in `IsSupGDSASeq`. -/
theorem isSupGDSASeq_step_eq {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) {N : ℕ} (β : Fin N → ℝ) (lam : ℝ)
    (y : H) (v : Fin N → H) (k : ℕ) :
    y + (∑ n : Fin N, β n • v n) +
        lam • (gdsaOp U q Ω ω k (y + ∑ n : Fin N, β n • v n) - y -
          ∑ n : Fin N, β n • v n) =
      krasnoselskiiAvg lam (gdsaOp U q Ω ω k) (y + ∑ n : Fin N, β n • v n) := by
  rw [krasnoselskiiAvg_apply]
  module

/-- In a real Hilbert space, for any globally convex and continuous objective $\varphi : H \to
\mathbb{R}$, any initial point $y_0 \in H$, inner step counts $N$, step sizes $\beta$, and
relaxation parameters $\lambda$, there exists a sequence generated by the superiorized GDSA
algorithm starting at $y_0$. -/
theorem exists_isSupGDSASeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ) (lam : ℕ → ℝ) (y₀ : H) :
    ∃ y : ℕ → H, y 0 = y₀ ∧ IsSupGDSASeq U q Ω ω φ N β lam y := by
  classical
  have hsub_ne : ∀ x : H, (Optimization.hilbertSubdiff φ x).Nonempty := fun x ↦
    nonempty_hilbertSubdiff_of_convex_continuousAt hφ_conv hφ_cont.continuousAt
  let chooseGrad : H → H := fun x ↦ Classical.choose (hsub_ne x)
  have hchooseGrad : ∀ x : H, chooseGrad x ∈ Optimization.hilbertSubdiff φ x :=
    fun x ↦ Classical.choose_spec (hsub_ne x)
  let stepDir : H → H := fun x ↦
    if (0 : H) ∈ Optimization.hilbertSubdiff φ x then 0
    else -(‖chooseGrad x‖⁻¹ • chooseGrad x)
  let pNat : (k : ℕ) → H → ℕ → H := fun k yk ↦
    Nat.rec 0 fun n acc ↦
      if hn : n < N k then acc + β k ⟨n, hn⟩ • stepDir (yk + acc) else acc
  let vOf : (k : ℕ) → H → Fin (N k) → H := fun k yk n ↦ stepDir (yk + pNat k yk n.1)
  let sOf : (k : ℕ) → H → Fin (N k) → H := fun k yk n ↦ chooseGrad (yk + pNat k yk n.1)
  have hpNat_eq : ∀ (k : ℕ) (yk : H) (n : ℕ), n ≤ N k →
      supPrefix (β k) (vOf k yk) n = pNat k yk n := by
    intro k yk n hn
    induction n with
    | zero => simp [pNat]
    | succ n ih =>
      have hn_lt : n < N k := hn
      rw [supPrefix_succ (β k) (vOf k yk) hn_lt, ih (Nat.le_of_lt hn_lt)]
      change pNat k yk n + β k ⟨n, hn_lt⟩ • stepDir (yk + pNat k yk n) =
        if h : n < N k then pNat k yk n + β k ⟨n, h⟩ • stepDir (yk + pNat k yk n)
        else pNat k yk n
      simp [hn_lt]
  let y : ℕ → H := Nat.rec y₀ fun k yk ↦
    krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (yk + ∑ n : Fin (N k), β k n • vOf k yk n)
  refine ⟨y, rfl, fun k ↦ sOf k (y k), fun k ↦ vOf k (y k), ?_, fun _ ↦ rfl⟩
  intro k n
  have hpref : supPrefix (β k) (vOf k (y k)) n.1 = pNat k (y k) n.1 :=
    hpNat_eq k (y k) n.1 n.2.le
  rw [hpref]
  exact ⟨hchooseGrad _, rfl⟩

private lemma norm_subgradient_dir_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {x s v : H}
    (hv : v = @ite H ((0 : H) ∈ Optimization.hilbertSubdiff φ x)
      (Classical.propDecidable _) 0 (-(‖s‖⁻¹ • s))) :
    ‖v‖ ≤ 1 := by
  classical
  rw [hv]
  split_ifs
  · simp
  · rw [norm_neg, norm_smul, norm_inv, norm_norm]
    by_cases h0 : ‖s‖ = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]

private lemma exists_bpr_rep_of_isSupGDSASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {φ : H → ℝ} {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {lam : ℕ → ℝ} {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y) :
    ∃ (β' : ℕ → ℝ) (w : ℕ → H),
      ((∀ k, 0 < β' k) ∧ Summable β') ∧
      Bornology.IsBounded (Set.range w) ∧
      (y 0 = y 0 ∧ ∀ k, y (k + 1) =
        krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (y k + β' k • w k)) := by
  obtain ⟨s, v, hsv, hy_step⟩ := hy
  let β' : ℕ → ℝ := fun k ↦ ∑ n : Fin (N k), β k n
  let w : ℕ → H := fun k ↦ (β' k)⁻¹ • ∑ n : Fin (N k), β k n • v k n
  have hβ'_pos : ∀ k, 0 < β' k := fun k ↦
    Finset.sum_pos (fun n _ ↦ hβ_pos k n) ⟨⟨0, hN k⟩, Finset.mem_univ _⟩
  have hw_bdd : Bornology.IsBounded (Set.range w) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hnorm_sum : ‖∑ n : Fin (N k), β k n • v k n‖ ≤ β' k := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_smul_of_nonneg (hβ_pos k n).le]
      exact mul_le_of_le_one_right (hβ_pos k n).le
        (norm_subgradient_dir_le_one (hsv k n).2)
    calc ‖w k‖ = (β' k)⁻¹ * ‖∑ n : Fin (N k), β k n • v k n‖ := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr (hβ'_pos k).le)]
      _ ≤ (β' k)⁻¹ * β' k := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (hβ'_pos k).le)
      _ = 1 := inv_mul_cancel₀ (hβ'_pos k).ne'
  refine ⟨β', w, ⟨hβ'_pos, hβ_sum⟩, hw_bdd, rfl, fun k ↦ ?_⟩
  rw [hy_step k]
  congr 2
  dsimp only [w]
  rw [smul_inv_smul₀ (hβ'_pos k).ne']

/-- Weak convergence of the superiorized GDSA algorithm in a real Hilbert space under
$\limsup$-admissibility and summability of the perturbation step sizes. -/
theorem supGDSA_weak_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {φ : H → ℝ} {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y) :
    ∃ z ∈ clusterFixedSet U q Ω ω,
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨β', w, hβ', hw_bdd, hy_rep⟩ := exists_bpr_rep_of_isSupGDSASeq hN hβ_pos hβ_sum hy
  have hbpr := gdsa_weak_bpr hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
  have hexact : ∀ (x₀ : H) (x : ℕ → H),
      x 0 = x₀ ∧ (∀ k, x (k + 1) = krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (x k)) →
      ∃ z ∈ clusterFixedSet U q Ω ω,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
    fun _ x ⟨_, hx⟩ ↦ gdsa_weak_conv hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum
      hne hadm hε hlam (x := x) fun k ↦ by rw [hx k, krasnoselskiiAvg_apply]; module
  exact hbpr hexact (y 0) β' w y hβ' hw_bdd hy_rep

/-- Strong convergence of the superiorized GDSA algorithm in a real Hilbert space when every
cluster operator is approximately shrinking and the cluster fixed-point family is boundedly
regular. -/
theorem supGDSA_strong_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1))
    {φ : H → ℝ} {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y) :
    ∃ z ∈ clusterFixedSet U q Ω ω, Tendsto y atTop (𝓝 z) := by
  obtain ⟨β', w, hβ', hw_bdd, hy_rep⟩ := exists_bpr_rep_of_isSupGDSASeq hN hβ_pos hβ_sum hy
  have hbpr := gdsa_strong_bpr hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
    hshrink hbreg
  have hexact : ∀ (x₀ : H) (x : ℕ → H),
      x 0 = x₀ ∧ (∀ k, x (k + 1) = krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (x k)) →
      ∃ z ∈ clusterFixedSet U q Ω ω, Tendsto x atTop (𝓝 z) :=
    fun _ x ⟨_, hx⟩ ↦ gdsa_strong_conv hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum
      hne hadm hε hlam hshrink hbreg (x := x) fun k ↦ by
        rw [hx k, krasnoselskiiAvg_apply]; module
  exact hbpr hexact (y 0) β' w y hβ' hw_bdd hy_rep

end SuperiorizedGDSA

/-! ### Auxiliary Subgradient Separation and Descent Lemmas -/

section AuxiliaryDescent

/-- On a neighborhood where $\varphi$ separates points near $z$ strictly below points near $y$,
$0 \notin \partial \varphi(\overline{y})$ and every subgradient
$v \in \partial \varphi(\overline{y})$ satisfies
$\langle \|v\|^{-1} v, \overline{z} - \overline{y} \rangle < 0$ for all
$\overline{z} \in B(z, r_2)$. -/
theorem aux_lem_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {y z : H} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsep : ∀ ybar ∈ Metric.ball y r₁, ∀ zbar ∈ Metric.ball z r₂, φ zbar < φ ybar)
    {ybar : H} (hybar : ybar ∈ Metric.ball y r₁) :
    (0 : H) ∉ Optimization.hilbertSubdiff φ ybar ∧
      ∀ v ∈ Optimization.hilbertSubdiff φ ybar, ∀ zbar ∈ Metric.ball z r₂,
        ⟪‖v‖⁻¹ • v, zbar - ybar⟫_ℝ < 0 := by
  have hz_lt : φ z < φ ybar := hsep ybar hybar z (Metric.mem_ball_self hr₂)
  have hzero : (0 : H) ∉ Optimization.hilbertSubdiff φ ybar := by
    intro h0
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp h0 z
    rw [inner_zero_left, add_zero] at hsub
    linarith
  refine ⟨hzero, fun v hv zbar hzbar ↦ ?_⟩
  have hv_ne : v ≠ 0 := fun h ↦ hzero (h ▸ hv)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hv zbar
  have hlt : φ zbar < φ ybar := hsep ybar hybar zbar hzbar
  have hinner : ⟪v, zbar - ybar⟫_ℝ < 0 := by linarith
  rw [real_inner_smul_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) hinner

/-- Under the separation hypothesis of `aux_lem_pos`, every subgradient
$v \in \partial \varphi(\overline{y})$ at $\overline{y} \in B(y, r_1)$ satisfies the quantitative
inner-product bound $\langle \|v\|^{-1} v, z - \overline{y} \rangle < -r_2 / 2$. -/
theorem aux_lem_inner_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {y z : H} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsep : ∀ ybar ∈ Metric.ball y r₁, ∀ zbar ∈ Metric.ball z r₂, φ zbar < φ ybar)
    {ybar : H} (hybar : ybar ∈ Metric.ball y r₁)
    {v : H} (hv : v ∈ Optimization.hilbertSubdiff φ ybar) :
    ⟪‖v‖⁻¹ • v, z - ybar⟫_ℝ < -(r₂ / 2) := by
  obtain ⟨hzero, hpos⟩ := aux_lem_pos hr₂ hsep hybar
  have hv_ne : v ≠ 0 := fun h ↦ hzero (h ▸ hv)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm]
  let zbar : H := z + (r₂ / 2) • u
  have hzbar : zbar ∈ Metric.ball z r₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : zbar - z = (r₂ / 2) • u := by simp [zbar]
    rw [hdiff, norm_smul_of_nonneg (by positivity), hu_norm, mul_one]
    linarith
  have hlt := hpos v hv zbar hzbar
  have hsplit : zbar - ybar = (z - ybar) + (r₂ / 2) • u := by simp [zbar]; abel
  change ⟪u, z - ybar⟫_ℝ < -(r₂ / 2)
  have hcalc : ⟪u, zbar - ybar⟫_ℝ = ⟪u, z - ybar⟫_ℝ + r₂ / 2 := by
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    ring
  linarith

private lemma norm_sub_sum_unit_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} {a : Fin p → ℝ} (ha : ∀ n : Fin p, 0 ≤ a n)
    {u : Fin p → H} (hu_norm : ∀ n : Fin p, ‖u n‖ = 1)
    {ybar z : H} {r₂ : ℝ}
    (hinner : ∀ n : Fin p, ⟪u n, z - (ybar - supPrefix a u n.1)⟫_ℝ ≤ -(r₂ / 2)) :
    ‖ybar - ∑ n : Fin p, a n • u n - z‖ ^ 2 ≤
      ‖ybar - z‖ ^ 2 - ∑ n : Fin p, (r₂ - a n) * a n := by
  have hstep : ∀ m : ℕ, m ≤ p →
      ‖ybar - supPrefix a u m - z‖ ^ 2 ≤
        ‖ybar - z‖ ^ 2 - ∑ i : Fin p, if i.1 < m then (r₂ - a i) * a i else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < p := hm
      let k : Fin p := ⟨m, hm_lt⟩
      let w : H := ybar - supPrefix a u m
      have hw_next : ybar - supPrefix a u (m + 1) = w - a k • u k := by
        rw [supPrefix_succ a u hm_lt]
        dsimp only [w, k]
        abel
      have hquad : ‖w - a k • u k - z‖ ^ 2 =
          ‖w - z‖ ^ 2 + 2 * a k * ⟪u k, z - w⟫_ℝ + (a k) ^ 2 := by
        rw [show w - a k • u k - z = (w - z) - a k • u k by abel, norm_sub_sq_real,
          norm_smul_of_nonneg (ha k), hu_norm k, mul_one]
        have hc : -2 * ⟪w - z, a k • u k⟫_ℝ = 2 * a k * ⟪u k, z - w⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_comm,
            show w - z = -(z - w) by abel, inner_neg_right]
          ring
        linarith
      have hprod : 2 * a k * ⟪u k, z - w⟫_ℝ ≤ -(r₂ * a k) := by
        have hk_le : ⟪u k, z - w⟫_ℝ ≤ -(r₂ / 2) := hinner k
        have hmul := mul_le_mul_of_nonneg_left hk_le (by linarith [ha k] : 0 ≤ 2 * a k)
        linarith
      have hih := ih (Nat.le_of_lt hm_lt)
      have hsum := sum_ite_lt_succ (fun i : Fin p ↦ (r₂ - a i) * a i) hm_lt
      rw [hw_next, hsum]
      change ‖w - a k • u k - z‖ ^ 2 ≤ _
      linarith
  simpa only [supPrefix_self, Fin.is_lt, ↓reduceIte] using hstep p le_rfl

/-- Finite-step squared-distance descent along normalized subgradient steps starting from
$\overline{y} \in B(y, r_1 / 2)$. -/
theorem aux_lem_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {y z : H} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsep : ∀ ybar ∈ Metric.ball y r₁, ∀ zbar ∈ Metric.ball z r₂, φ zbar < φ ybar)
    {p : ℕ} {a : Fin p → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_sum : ∑ n : Fin p, a n < r₁ / 2)
    {v : Fin p → H} (hv_ne : ∀ n, v n ≠ 0) {ybar : H}
    (hv_sub : ∀ n : Fin p,
      v n ∈ Optimization.hilbertSubdiff φ
        (ybar - supPrefix a (fun i ↦ ‖v i‖⁻¹ • v i) n.1))
    (hybar : ybar ∈ Metric.ball y (r₁ / 2)) :
    ‖ybar - ∑ n : Fin p, a n • (‖v n‖⁻¹ • v n) - z‖ ^ 2 ≤
      ‖ybar - z‖ ^ 2 - ∑ n : Fin p, (r₂ - a n) * a n := by
  let u : Fin p → H := fun i ↦ ‖v i‖⁻¹ • v i
  have hu_norm : ∀ n : Fin p, ‖u n‖ = 1 := fun n ↦ by
    simp only [u, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
  have hinner : ∀ n : Fin p, ⟪u n, z - (ybar - supPrefix a u n.1)⟫_ℝ ≤ -(r₂ / 2) := by
    intro n
    have hpref_norm : ‖supPrefix a u n.1‖ < r₁ / 2 := by
      have hle : ‖supPrefix a u n.1‖ ≤ ∑ i : Fin p, a i :=
        norm_supPrefix_le_sum (fun i ↦ (ha_pos i).le) (fun i ↦ (hu_norm i).le) n.1
      exact hle.trans_lt ha_sum
    have hw_ball : ybar - supPrefix a u n.1 ∈ Metric.ball y r₁ := by
      rw [Metric.mem_ball] at hybar ⊢
      have htri := dist_triangle (ybar - supPrefix a u n.1) ybar y
      have hd : dist (ybar - supPrefix a u n.1) ybar = ‖supPrefix a u n.1‖ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith
    exact (aux_lem_inner_lt hr₂ hsep hw_ball (hv_sub n)).le
  exact norm_sub_sum_unit_sq_le (fun n ↦ (ha_pos n).le) hu_norm hinner

/-- For any continuous objective $\varphi : H \to \mathbb{R}$, set $C \subseteq H$, minimizer
$z \in C_{\min}$, and non-minimizer $y \in C \setminus C_{\min}$, there exist radii $r_1, r_2 > 0$
satisfying the three subgradient separation and descent assertions on $B(y, r_1)$ and
$B(z, r_2)$. -/
theorem aux_lem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} {φ : H → ℝ} (hφ_cont : Continuous φ) {y z : H}
    (hyC : y ∈ C) (hz : z ∈ constrainedMinSet C φ) (hy_not : y ∉ constrainedMinSet C φ) :
    ∃ r₁ > 0, ∃ r₂ > 0,
      (∀ ybar ∈ Metric.ball y r₁,
        (0 : H) ∉ Optimization.hilbertSubdiff φ ybar ∧
        ∀ v ∈ Optimization.hilbertSubdiff φ ybar, ∀ zbar ∈ Metric.ball z r₂,
          ⟪‖v‖⁻¹ • v, zbar - ybar⟫_ℝ < 0) ∧
      (∀ ybar ∈ Metric.ball y r₁, ∀ v ∈ Optimization.hilbertSubdiff φ ybar,
        ⟪‖v‖⁻¹ • v, z - ybar⟫_ℝ < -(r₂ / 2)) ∧
      (∀ (p : ℕ) (a : Fin p → ℝ) (v : Fin p → H) (ybar : H),
        (∀ n, 0 < a n) → ∑ n : Fin p, a n < r₁ / 2 → (∀ n, v n ≠ 0) →
        (∀ n : Fin p, v n ∈ Optimization.hilbertSubdiff φ
          (ybar - supPrefix a (fun i ↦ ‖v i‖⁻¹ • v i) n.1)) →
        ybar ∈ Metric.ball y (r₁ / 2) →
        ‖ybar - ∑ n : Fin p, a n • (‖v n‖⁻¹ • v n) - z‖ ^ 2 ≤
          ‖ybar - z‖ ^ 2 - ∑ n : Fin p, (r₂ - a n) * a n) := by
  have hlt_yz : φ z < φ y := by
    rw [mem_constrainedMinSet_iff] at hy_not
    have hnot : ¬ ∀ w ∈ C, φ y ≤ φ w := fun h ↦ hy_not ⟨hyC, h⟩
    push Not at hnot
    obtain ⟨w, hwC, hw_lt⟩ := hnot
    exact (hz.2 w hwC).trans_lt hw_lt
  let δ : ℝ := (φ y - φ z) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨r₁, hr₁, hy_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp (hφ_cont.continuousAt (x := y)) δ hδ
  obtain ⟨r₂, hr₂, hz_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp (hφ_cont.continuousAt (x := z)) δ hδ
  have hsep : ∀ ybar ∈ Metric.ball y r₁, ∀ zbar ∈ Metric.ball z r₂, φ zbar < φ ybar := by
    intro ybar hybar zbar hzbar
    have hy' : |φ ybar - φ y| < δ := by
      simpa only [Real.dist_eq] using hy_ball (Metric.mem_ball.mp hybar)
    have hz' : |φ zbar - φ z| < δ := by
      simpa only [Real.dist_eq] using hz_ball (Metric.mem_ball.mp hzbar)
    have hy_low : φ y - δ < φ ybar := by linarith [(abs_lt.mp hy').1]
    have hz_high : φ zbar < φ z + δ := by linarith [(abs_lt.mp hz').2]
    dsimp only [δ] at hy_low hz_high
    linarith
  exact ⟨r₁, hr₁, r₂, hr₂,
    fun _ hybar ↦ aux_lem_pos hr₂ hsep hybar,
    fun _ hybar _ hv ↦ aux_lem_inner_lt hr₂ hsep hybar hv,
    fun _ _ _ _ ha_pos ha_sum hv_ne hv_sub hybar ↦
      aux_lem_descent hr₂ hsep ha_pos ha_sum hv_ne hv_sub hybar⟩

end AuxiliaryDescent

/-! ### Strict Fejér Monotonicity and Theorem of Alternatives -/

section StrictFejerAlternatives

private lemma exists_uniform_subgrad_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {φ : H → ℝ} (hφ_cont : Continuous φ)
    {y_star z₀ : H} (hyC : y_star ∈ C) (hz₀ : z₀ ∈ constrainedMinSet C φ)
    (hy_not : y_star ∉ constrainedMinSet C φ) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∀ ybar ∈ Metric.ball y_star r₁,
      ∀ g ∈ Optimization.hilbertSubdiff φ ybar,
        g ≠ 0 ∧ ∀ z ∈ constrainedMinSet C φ, ⟪‖g‖⁻¹ • g, z - ybar⟫_ℝ < -(r₂ / 2) := by
  have hz_eq : ∀ z ∈ constrainedMinSet C φ, φ z = φ z₀ := fun z hz ↦
    le_antisymm (hz.2 z₀ hz₀.1) (hz₀.2 z hz.1)
  have hlt_yz : φ z₀ < φ y_star := by
    rw [mem_constrainedMinSet_iff] at hy_not
    have hnot : ¬ ∀ w ∈ C, φ y_star ≤ φ w := fun h ↦ hy_not ⟨hyC, h⟩
    push Not at hnot
    obtain ⟨w, hwC, hw_lt⟩ := hnot
    exact (hz₀.2 w hwC).trans_lt hw_lt
  let δ : ℝ := (φ y_star - φ z₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨r, hr, hball⟩ :=
    Metric.tendsto_nhds_nhds.mp (hφ_cont.continuousAt (x := y_star)) (min δ 1) hmin_pos
  have hball_bounds : ∀ x ∈ Metric.ball y_star r, φ z₀ + δ < φ x ∧ φ x < φ y_star + 1 := by
    intro x hx
    have hdist : |φ x - φ y_star| < min δ 1 := by
      simpa only [Real.dist_eq] using hball (Metric.mem_ball.mp hx)
    have h1 : φ y_star - δ < φ x := by linarith [(abs_lt.mp hdist).1, min_le_left δ 1]
    have h2 : φ x < φ y_star + 1 := by linarith [(abs_lt.mp hdist).2, min_le_right δ 1]
    exact ⟨by dsimp only [δ] at h1 ⊢; linarith, h2⟩
  let r₁ : ℝ := r / 2
  have hr₁ : 0 < r₁ := by positivity
  let M : ℝ := ((φ y_star + 1) - (φ z₀ + δ)) / r₁
  have hM : 0 < M := by
    dsimp only [M, δ]
    exact div_pos (by linarith) hr₁
  let r₂ : ℝ := 2 * (δ / M)
  have hr₂ : 0 < r₂ := by positivity
  refine ⟨r₁, hr₁, r₂, hr₂, fun ybar hybar g hg ↦ ?_⟩
  have hr₁_eq : r₁ = r / 2 := rfl
  have hybar_r : ybar ∈ Metric.ball y_star r :=
    Metric.ball_subset_ball (by linarith) hybar
  have hybar_low : φ z₀ + δ < φ ybar := (hball_bounds ybar hybar_r).1
  have hg_ne : g ≠ 0 := by
    intro hg0
    subst hg0
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg z₀
    rw [inner_zero_left, add_zero] at hsub
    linarith
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hg_le : ‖g‖ ≤ M := by
    let x : H := ybar + (r₁ / ‖g‖) • g
    have hx_ball : x ∈ Metric.ball y_star r := by
      rw [Metric.mem_ball] at hybar ⊢
      have htri := dist_triangle x ybar y_star
      have hdx : dist x ybar = r₁ := by
        rw [dist_eq_norm]
        have hdiff : x - ybar = (r₁ / ‖g‖) • g := by simp [x]
        rw [hdiff, norm_smul_of_nonneg (div_nonneg hr₁.le hg_pos.le),
          div_mul_cancel₀ r₁ hg_pos.ne']
      linarith
    have hx_high : φ x < φ y_star + 1 := (hball_bounds x hx_ball).2
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg x
    have hdiff_x : x - ybar = (r₁ / ‖g‖) • g := by simp [x]
    have hinner_x : ⟪g, x - ybar⟫_ℝ = r₁ * ‖g‖ := by
      rw [hdiff_x, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hg_pos.ne']
    rw [hinner_x] at hsub
    have hmul_lt : r₁ * ‖g‖ < (φ y_star + 1) - (φ z₀ + δ) := by linarith
    dsimp only [M]
    exact ((lt_div_iff₀ hr₁).mpr (by linarith)).le
  refine ⟨hg_ne, fun z hz ↦ ?_⟩
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg z
  rw [hz_eq z hz] at hsub
  have hinner_lt : ⟪g, z - ybar⟫_ℝ < -δ := by linarith
  have hdiv_le : δ / M ≤ δ / ‖g‖ := div_le_div_of_nonneg_left hδ.le hg_pos hg_le
  have hr₂_half : r₂ / 2 = δ / M := by dsimp only [r₂]; ring
  rw [real_inner_smul_left]
  calc ‖g‖⁻¹ * ⟪g, z - ybar⟫_ℝ < ‖g‖⁻¹ * (-δ) :=
        mul_lt_mul_of_pos_left hinner_lt (inv_pos.mpr hg_pos)
    _ = -(δ / ‖g‖) := by rw [mul_neg, inv_mul_eq_div]
    _ ≤ -(δ / M) := by linarith
    _ = -(r₂ / 2) := by rw [hr₂_half]

/-- **Theorem of alternatives for the superiorized GDSA algorithm** (repaired with a tail
fixed-point inclusion): if a superiorized GDSA sequence $y$ converges strongly to
$y_* \in C$ and $C \subseteq \mathrm{Fix}(T_{(\Omega_k, \omega_k)})$ holds eventually, then
either $y_* \in C_{\min}$, or $y_* \notin C_{\min}$ and some tail of $y$ is strictly Fejér
monotone with respect to $C_{\min}$ with a uniform positive step-wise descent sequence $u_k$. -/
theorem supGDSA_strict_fejer_alternatives {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {φ : H → ℝ} (hφ_cont : Continuous φ)
    {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y)
    {y_star : H} (hyC : y_star ∈ clusterFixedSet U q Ω ω)
    (hy_lim : Tendsto y atTop (𝓝 y_star))
    (htail_fix : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      clusterFixedSet U q Ω ω ⊆ Function.fixedPoints (gdsaOp U q Ω ω k)) :
    Xor (y_star ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ)
      (y_star ∉ constrainedMinSet (clusterFixedSet U q Ω ω) φ ∧
        ∃ k₀ : ℕ,
          IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U q Ω ω) φ)
            (fun k ↦ y (k₀ + k)) ∧
          ∃ u : ℕ → ℝ, (∀ k ≥ k₀, 0 < u k) ∧
            ∀ z ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ, ∀ k ≥ k₀,
              ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k) := by
  let C : Set H := clusterFixedSet U q Ω ω
  let C_min : Set H := constrainedMinSet C φ
  have hT_lip : ∀ k, LipschitzWith 1 (krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := fun k ↦
    (isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp
      hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam k).2
  by_cases hmem : y_star ∈ C_min
  · exact Or.inl ⟨hmem, fun h ↦ h.1 hmem⟩
  · refine Or.inr ⟨⟨hmem, ?_⟩, hmem⟩
    obtain ⟨k₁, hk₁⟩ := htail_fix
    rcases C_min.eq_empty_or_nonempty with hmin_empty | ⟨z₀, hz₀⟩
    · refine ⟨k₁, ?_, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun z hz ↦ ?_⟩
      · intro z hz
        change z ∈ C_min at hz
        rw [hmin_empty] at hz
        exact False.elim hz
      · change z ∈ C_min at hz
        rw [hmin_empty] at hz
        exact False.elim hz
    · obtain ⟨r₁, hr₁, r₂, hr₂, hsub_unif⟩ :=
        exists_uniform_subgrad_bound hφ_cont hyC hz₀ hmem
      obtain ⟨s, v, hsv, hy_step⟩ := hy
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy_lim (r₁ / 2) (by positivity)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hβ_sum.tendsto_atTop_zero
        (min (r₁ / 2) r₂) (lt_min (by positivity) hr₂)
      let k₀ : ℕ := max k₁ (max K₁ K₂)
      let u : ℕ → ℝ := fun k ↦ ∑ n : Fin (N k), (r₂ - β k n) * β k n
      have hβ_lt : ∀ k ≥ k₀, ∑ n : Fin (N k), β k n < min (r₁ / 2) r₂ := fun k hk ↦ by
        have hk₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans ((le_max_right k₁ _).trans hk)
        have hsum_nn : 0 ≤ ∑ n : Fin (N k), β k n :=
          Finset.sum_nonneg fun n _ ↦ (hβ_pos k n).le
        have hdist := hK₂ k hk₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hdist
        exact hdist
      have hu_pos : ∀ k ≥ k₀, 0 < u k := fun k hk ↦ by
        have hsum_lt : ∑ n : Fin (N k), β k n < r₂ :=
          (hβ_lt k hk).trans_le (min_le_right _ _)
        refine Finset.sum_pos (fun n _ ↦ ?_) ⟨⟨0, hN k⟩, Finset.mem_univ _⟩
        have hsingle : β k n ≤ ∑ i : Fin (N k), β k i :=
          Finset.single_le_sum (fun i _ ↦ (hβ_pos k i).le) (Finset.mem_univ n)
        exact mul_pos (by linarith) (hβ_pos k n)
      have hdescent : ∀ z ∈ C_min, ∀ k ≥ k₀,
          ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k := by
        intro z hz k hk
        have hk₁_le : k₁ ≤ k := (le_max_left k₁ _).trans hk
        have hkK₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans ((le_max_right k₁ _).trans hk)
        have hyk_ball : y k ∈ Metric.ball y_star (r₁ / 2) := hK₁ k hkK₁
        have hsum_lt_r₁ : ∑ n : Fin (N k), β k n < r₁ / 2 :=
          (hβ_lt k hk).trans_le (min_le_left _ _)
        have hv_norm : ∀ i : Fin (N k), ‖v k i‖ ≤ 1 := fun i ↦
          norm_subgradient_dir_le_one (hsv k i).2
        have hloc_ball : ∀ n : Fin (N k),
            y k + supPrefix (β k) (v k) n.1 ∈ Metric.ball y_star r₁ := fun n ↦ by
          have hpref_norm : ‖supPrefix (β k) (v k) n.1‖ < r₁ / 2 :=
            (norm_supPrefix_le_sum (fun i ↦ (hβ_pos k i).le) hv_norm n.1).trans_lt hsum_lt_r₁
          rw [Metric.mem_ball] at hyk_ball ⊢
          have htri := dist_triangle (y k + supPrefix (β k) (v k) n.1) (y k) y_star
          have hd : dist (y k + supPrefix (β k) (v k) n.1) (y k) =
              ‖supPrefix (β k) (v k) n.1‖ := by
            rw [dist_eq_norm, add_sub_cancel_left]
          linarith
        have hnot0 : ∀ n : Fin (N k),
            (0 : H) ∉ Optimization.hilbertSubdiff φ (y k + supPrefix (β k) (v k) n.1) :=
          fun n h0 ↦ (hsub_unif _ (hloc_ball n) 0 h0).1 rfl
        have hv_neg : ∀ n : Fin (N k), v k n = -(‖s k n‖⁻¹ • s k n) := fun n ↦ by
          rw [(hsv k n).2]
          split_ifs with h0
          · exact False.elim (hnot0 n h0)
          · rfl
        let sUnit : Fin (N k) → H := fun n ↦ ‖s k n‖⁻¹ • s k n
        have hsUnit_norm : ∀ n : Fin (N k), ‖sUnit n‖ = 1 := fun n ↦ by
          have hs_ne : s k n ≠ 0 := (hsub_unif _ (hloc_ball n) (s k n) (hsv k n).1).1
          simp only [sUnit, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)]
        have hv_eq_neg : v k = fun n ↦ -sUnit n := funext hv_neg
        have hpref_sub : ∀ n : Fin (N k),
            y k + supPrefix (β k) (v k) n.1 = y k - supPrefix (β k) sUnit n.1 := fun n ↦ by
          rw [hv_eq_neg, supPrefix_neg, sub_eq_add_neg]
        have hinner_k : ∀ n : Fin (N k),
            ⟪sUnit n, z - (y k - supPrefix (β k) sUnit n.1)⟫_ℝ ≤ -(r₂ / 2) := fun n ↦ by
          rw [← hpref_sub n]
          exact ((hsub_unif _ (hloc_ball n) (s k n) (hsv k n).1).2 z hz).le
        have hstep_pert := norm_sub_sum_unit_sq_le
          (fun n ↦ (hβ_pos k n).le) hsUnit_norm hinner_k
        have hpert_eq : y k + ∑ n : Fin (N k), β k n • v k n =
            y k - ∑ n : Fin (N k), β k n • sUnit n := by
          rw [hv_eq_neg]
          simp only [smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
        have hz_fix : krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) z = z := by
          have hgdsa_z : gdsaOp U q Ω ω k z = z := hk₁ k hk₁_le (constrainedMinSet_subset C φ hz)
          rw [krasnoselskiiAvg_apply, hgdsa_z]
          module
        have hlip_norm : ‖y (k + 1) - z‖ ≤ ‖(y k + ∑ n : Fin (N k), β k n • v k n) - z‖ := by
          rw [hy_step k]
          conv_lhs => rw [← hz_fix]
          simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
            (hT_lip k).dist_le_mul (y k + ∑ n : Fin (N k), β k n • v k n) z
        have hlip_sq : ‖y (k + 1) - z‖ ^ 2 ≤
            ‖(y k + ∑ n : Fin (N k), β k n • v k n) - z‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip_norm 2
        rw [hpert_eq] at hlip_sq
        exact hlip_sq.trans hstep_pert
      refine ⟨k₀, ?_, u, hu_pos, hdescent⟩
      intro z hz k
      have hk_ge : k₀ ≤ k₀ + k := Nat.le_add_right k₀ k
      have hsq : ‖y (k₀ + (k + 1)) - z‖ ^ 2 < ‖y (k₀ + k) - z‖ ^ 2 := by
        rw [show k₀ + (k + 1) = (k₀ + k) + 1 by omega]
        linarith [hdescent z hz (k₀ + k) hk_ge, hu_pos (k₀ + k) hk_ge]
      by_contra hnot
      push Not at hnot
      exact absurd (pow_le_pow_left₀ (norm_nonneg _) hnot 2) hsq.not_ge

/-- Variant of `supGDSA_strict_fejer_alternatives` assuming that all tail GDSA operators
eventually belong to the cluster operator set `clusterOps U q Ω ω`. -/
theorem supGDSA_strict_fejer_alternatives_of_clusterOps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {φ : H → ℝ} (hφ_cont : Continuous φ)
    {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y)
    {y_star : H} (hyC : y_star ∈ clusterFixedSet U q Ω ω)
    (hy_lim : Tendsto y atTop (𝓝 y_star))
    (htail_ops : ∃ k₁ : ℕ, ∀ k ≥ k₁, gdsaOp U q Ω ω k ∈ clusterOps U q Ω ω) :
    Xor (y_star ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ)
      (y_star ∉ constrainedMinSet (clusterFixedSet U q Ω ω) φ ∧
        ∃ k₀ : ℕ,
          IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U q Ω ω) φ)
            (fun k ↦ y (k₀ + k)) ∧
          ∃ u : ℕ → ℝ, (∀ k ≥ k₀, 0 < u k) ∧
            ∀ z ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ, ∀ k ≥ k₀,
              ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k) := by
  obtain ⟨k₁, hk₁⟩ := htail_ops
  exact supGDSA_strict_fejer_alternatives hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum
    hφ_cont hN hβ_pos hβ_sum hε hlam hy hyC hy_lim
    ⟨k₁, fun k hk z hz ↦ mem_clusterFixedSet_iff.mp hz _ (hk₁ k hk)⟩

/-- Combined strong convergence and strict Fejér monotonicity alternatives for the superiorized
GDSA algorithm under $\limsup$-admissibility, approximate shrinking of cluster operators, and
bounded regularity of the cluster fixed-point family. -/
theorem supGDSA_admissible_strong_alternatives {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H}
    {α : Fin m → ℝ} (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {φ : H → ℝ} (hφ_cont : Continuous φ)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {β : ∀ k, Fin (N k) → ℝ}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1))
    {y : ℕ → H} (hy : IsSupGDSASeq U q Ω ω φ N β lam y) :
    ∃ y_star ∈ clusterFixedSet U q Ω ω,
      Tendsto y atTop (𝓝 y_star) ∧
      Xor (y_star ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ)
        (y_star ∉ constrainedMinSet (clusterFixedSet U q Ω ω) φ ∧
          ∃ k₀ : ℕ,
            IsStrictlyFejerMonotone (constrainedMinSet (clusterFixedSet U q Ω ω) φ)
              (fun k ↦ y (k₀ + k)) ∧
            ∃ u : ℕ → ℝ, (∀ k ≥ k₀, 0 < u k) ∧
              ∀ z ∈ constrainedMinSet (clusterFixedSet U q Ω ω) φ, ∀ k ≥ k₀,
                ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 - u k) := by
  obtain ⟨y_star, hyC, hy_lim⟩ := supGDSA_strong_conv hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg
    hω_sum hne hadm hε hlam hshrink hbreg hN hβ_pos hβ_sum hy
  exact ⟨y_star, hyC, hy_lim,
    supGDSA_strict_fejer_alternatives_of_clusterOps hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg
      hω_sum hφ_cont hN hβ_pos hβ_sum hε hlam hy hyC hy_lim ⟨0, fun k _ ↦ hadm.1 k⟩⟩

end StrictFejerAlternatives

end Papers.arxiv_2507_00717
