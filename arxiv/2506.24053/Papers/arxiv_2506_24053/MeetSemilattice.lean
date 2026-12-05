module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Krushnachandra
   Panigrahy, "Positivity of GCD tensors and their determinants", arXiv:2506.24053,
   https://arxiv.org/abs/2506.24053, DOI: https://doi.org/10.1016/j.laa.2025.11.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.GeneralProduct
public import Papers.arxiv_2506_24053.Defs

/-!
# Meet Tensors on General Meet Semilattices (`arXiv:2506.24053v2`, Section 4)

Complete formalization of Section 4 (`\label{sec:poset}`, lines 554–623) of Choudhury–Panigrahy,
*Positivity of GCD tensors and their determinants* (`arXiv:2506.24053v2`) on Mathlib's canonical
`[SemilatticeInf U]` carrier (without imposing `[OrderTop U]`, `[LocallyFiniteOrder U]`, or
`[DecidableEq U]`):

## Main declarations

* `IsMeetClosed`, `genMeetTotient`: meet-closed finite subsets of a meet semilattice
  (Definition 4.3(i)) and Bhat's generalized Euler totient $\Psi_{S, g}$ on a finite subset of any
  partially ordered set (Definition 4.3(ii)), with exact recurrence `genMeetTotient_eq_sub` and
  order-ideal sum identity `sum_genMeetTotient_filter_le`.
* `leRectMatrix`, `exists_perm_le_imp_le`, `det_leRectMatrix_self_of_le_imp_le`,
  `det_leRectMatrix_self`, `span_cols_leRectMatrix_eq_top`: poset incidence matrix
  $e_{ij} = \mathbf{1}_{f_j \le s_i}$, linear-extension topological sorting of finite subsets of
  arbitrary posets, unit lower triangularity and determinant $1$ of square poset incidence
  matrices, and full column span.
* `meetTensor`: $m$-th order $n$-dimensional meet tensor $\mathcal{T}_{[S]}^g$ on
  `[SemilatticeInf U]` (`1 ≤ m`, Definition 4.2), with symmetry, permutation congruence,
  Theorem 4.4 (`\label{thm:mtscp}`, `meetTensor_eq_sum_genMeetTotient_symOuterPow`), Lemma 4.5
  (`\label{lma:factmtnsr}`, `meetTensor_eq_seqRectModeProd_diagonal`,
  `meetTensor_eq_rectAllModeProd_diagonal`), and the square Shao `genProd` factorization
  `meetTensor_eq_genProd_diagonal` readying Theorem 4.6.
* `DivisibilityPosNat`, `meetTensor_divisibilityPosNat_eq_gcdTensor`, and
  `meetTensor_finset_inter_witness`: specialization bridge recovering `gcdTensor` on the
  divisibility meet semilattice $(\mathbb{N}_+, \mid)$ and a concrete non-linear, top-free intended
  domain witness on `(Finset ℕ, ∩)`.

## Source correspondence

* `GCD-tensor-v9.tex` (`arXiv:2506.24053v2`,
  lines 554–623):
  - Definition 4.1 (lines 556–563): Mathlib's `SemilatticeInf`.
  - Definition 4.2 (lines 564–570): `meetTensor`, `isSymmetric_meetTensor`.
  - Definition 4.3 & Incidence Matrix $E$ (lines 572–591): `IsMeetClosed`, `genMeetTotient`,
    `genMeetTotient_eq_sub`, `sum_genMeetTotient_filter_le`, `leRectMatrix`.
  - Theorem 4.4 (`\label{thm:mtscp}`, lines 593–599):
    `meetTensor_eq_sum_genMeetTotient_symOuterPow`.
  - Lemma 4.5 (`\label{lma:factmtnsr}`, lines 602–615) & square `genProd` factorization for
    Theorem 4.6: `meetTensor_eq_rectAllModeProd_diagonal`,
    `meetTensor_eq_seqRectModeProd_diagonal`, `meetTensor_eq_genProd_diagonal`,
    `exists_perm_le_imp_le`, `det_leRectMatrix_self_of_le_imp_le`, `det_leRectMatrix_self`.
-/

public section

namespace CubicTensor
export PaperLib.CubicTensor (genProd rectAllModeProd seqRectModeProd IsPermCongruent)
end CubicTensor

open scoped Matrix

namespace Papers.arxiv_2506_24053

open CubicTensor PaperLib.CubicTensor

/-! ### Section 1: Meet-closed finite sets and generalized Euler totient on posets -/


/-- A finite subset `S` of a meet semilattice `U` is **meet-closed** (Definition 4.3(i), Bhat 1991)
if `x ⊓ y ∈ S` whenever `x ∈ S` and `y ∈ S`. -/
def IsMeetClosed {U : Type*} [SemilatticeInf U] (S : Finset U) : Prop :=
  ∀ ⦃x : U⦄, x ∈ S → ∀ ⦃y : U⦄, y ∈ S → x ⊓ y ∈ S

theorem isMeetClosed_def {U : Type*} [SemilatticeInf U] (S : Finset U) :
    IsMeetClosed S = (∀ ⦃x : U⦄, x ∈ S → ∀ ⦃y : U⦄, y ∈ S → x ⊓ y ∈ S) := by rfl

@[simp, grind =] theorem isMeetClosed_iff {U : Type*} [SemilatticeInf U] {S : Finset U} :
    IsMeetClosed S ↔ ∀ ⦃x : U⦄, x ∈ S → ∀ ⦃y : U⦄, y ∈ S → x ⊓ y ∈ S := by rfl

/-- Binary meet closure for `IsMeetClosed`. -/
theorem IsMeetClosed.inf_mem {U : Type*} [SemilatticeInf U] {S : Finset U} (hS : IsMeetClosed S)
    {x y : U} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  hS hx hy

/-- Nonempty `Finset.inf'` closure for `IsMeetClosed`. -/
theorem IsMeetClosed.inf'_mem {ι U : Type*} [SemilatticeInf U] {S : Finset U}
    (hS : IsMeetClosed S) {t : Finset ι} (ht : t.Nonempty) {f : ι → U}
    (hf : ∀ i ∈ t, f i ∈ S) : t.inf' ht f ∈ S := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.inf'_cons hne]
    exact hS.inf_mem (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private noncomputable def genMeetTotientAux {U : Type*} [PartialOrder U] [DecidableEq U]
    [DecidableLT U] (S : Finset U) (g : U → ℝ) (x : U) : ℝ :=
  if x ∈ S then
    g x - ∑ y ∈ (S.filter (· < x)).attach, genMeetTotientAux S g y.1
  else 0
termination_by (S.filter (· < x)).card
decreasing_by
  rcases Finset.mem_filter.mp y.2 with ⟨_, hyx⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rcases Finset.mem_filter.mp hz with ⟨hzS, hzy⟩
    exact Finset.mem_filter.mpr ⟨hzS, hzy.trans hyx⟩
  · have hy_in : y.1 ∈ S.filter (· < y.1) := (Finset.ext_iff.mp heq y.1).mpr y.2
    exact lt_irrefl y.1 (Finset.mem_filter.mp hy_in).2

private lemma genMeetTotientAux_eq_sub {U : Type*} [PartialOrder U] [DecidableEq U]
    [DecidableLT U] {S : Finset U} (g : U → ℝ) {x : U} (hx : x ∈ S) :
    genMeetTotientAux S g x = g x - ∑ y ∈ S.filter (· < x), genMeetTotientAux S g y := by
  conv_lhs => rw [genMeetTotientAux]
  rw [ite_eq_left hx, Finset.sum_attach]

private lemma genMeetTotientAux_of_notMem {U : Type*} [PartialOrder U] [DecidableEq U]
    [DecidableLT U] {S : Finset U} (g : U → ℝ) {x : U} (hx : x ∉ S) :
    genMeetTotientAux S g x = 0 := by
  conv_lhs => rw [genMeetTotientAux]
  exact ite_eq_right hx

private lemma genMeetTotientAux_congr {U : Type*} [PartialOrder U]
    (instEq₁ instEq₂ : DecidableEq U) (instLT₁ instLT₂ : DecidableLT U)
    (S : Finset U) (g : U → ℝ) :
    ∀ x : U, @genMeetTotientAux U _ instEq₁ instLT₁ S g x =
      @genMeetTotientAux U _ instEq₂ instLT₂ S g x := by
  intro x
  suffices ∀ (k : ℕ) (z : U), (@Finset.filter U (· < z) (fun a ↦ instLT₁ a z) S).card = k →
      @genMeetTotientAux U _ instEq₁ instLT₁ S g z =
        @genMeetTotientAux U _ instEq₂ instLT₂ S g z from
    this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hk
    by_cases hz : z ∈ S
    · rw [@genMeetTotientAux_eq_sub U _ instEq₁ instLT₁ S g z hz,
        @genMeetTotientAux_eq_sub U _ instEq₂ instLT₂ S g z hz]
      congr 1
      have hset : @Finset.filter U (· < z) (fun a ↦ instLT₁ a z) S =
          @Finset.filter U (· < z) (fun a ↦ instLT₂ a z) S := by
        ext y; simp [@Finset.mem_filter]
      rw [hset]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_iff : y ∈ S ∧ y < z := (@Finset.mem_filter U _ (fun a ↦ instLT₂ a z) S y).mp hy
      have hlt : (@Finset.filter U (· < y) (fun a ↦ instLT₁ a y) S).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩)
        · rcases (@Finset.mem_filter U _ (fun a ↦ instLT₁ a y) S w).mp hw with ⟨hwS, hwy⟩
          exact (@Finset.mem_filter U _ (fun a ↦ instLT₁ a z) S w).mpr ⟨hwS, hwy.trans hy_iff.2⟩
        · have hy_in : y ∈ @Finset.filter U (· < y) (fun a ↦ instLT₁ a y) S :=
            heq ▸ (@Finset.mem_filter U _ (fun a ↦ instLT₁ a z) S y).mpr ⟨hy_iff.1, hy_iff.2⟩
          exact lt_irrefl y ((@Finset.mem_filter U _ (fun a ↦ instLT₁ a y) S y).mp hy_in).2
      exact ih _ hlt y rfl
    · rw [@genMeetTotientAux_of_notMem U _ instEq₁ instLT₁ S g z hz,
        @genMeetTotientAux_of_notMem U _ instEq₂ instLT₂ S g z hz]

/-- **Generalized Euler totient function** $\Psi_{S, g}(x)$ on a finite subset `S : Finset U` of a
partially ordered set `U` with respect to `g : U → ℝ` (Definition 4.3(ii), Bhat 1991), satisfying
`Ψ_{S, g}(x) = g x - ∑_{y ∈ S, y < x} Ψ_{S, g}(y)` for `x ∈ S` (and `0` outside `S`). -/
noncomputable def genMeetTotient {U : Type*} [PartialOrder U] (S : Finset U) (g : U → ℝ)
    (x : U) : ℝ := by
  classical
  exact genMeetTotientAux S g x

/-- Outside `S`, `genMeetTotient S g x = 0`. -/
theorem genMeetTotient_of_notMem {U : Type*} [PartialOrder U] {S : Finset U} (g : U → ℝ)
    {x : U} (hx : x ∉ S) : genMeetTotient S g x = 0 := by
  classical
  unfold genMeetTotient
  exact genMeetTotientAux_of_notMem g hx

/-- **Exact Definition 4.3(ii) recurrence** for `genMeetTotient`: for `x ∈ S`,
`genMeetTotient S g x = g x - ∑ y ∈ (S.erase x).filter (· ≤ x), genMeetTotient S g y`. -/
theorem genMeetTotient_eq_sub {U : Type*} [PartialOrder U] [DecidableEq U] [DecidableLE U]
    {S : Finset U} (g : U → ℝ) {x : U} (hx : x ∈ S) :
    genMeetTotient S g x = g x - ∑ y ∈ (S.erase x).filter (· ≤ x), genMeetTotient S g y := by
  let instLT : DecidableLT U := fun a b ↦ decidable_of_iff (a ≤ b ∧ a ≠ b) lt_iff_le_and_ne.symm
  have heq (z : U) : genMeetTotient S g z = @genMeetTotientAux U _ _ instLT S g z := by
    unfold genMeetTotient
    exact genMeetTotientAux_congr _ _ _ instLT S g z
  have hfilt : (S.erase x).filter (· ≤ x) = @Finset.filter U (· < x) (fun a ↦ instLT a x) S := by
    ext y; simp only [@Finset.mem_filter, Finset.mem_erase, lt_iff_le_and_ne]; tauto
  rw [heq x, @genMeetTotientAux_eq_sub U _ _ instLT S g x hx, hfilt]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ (heq y).symm

theorem genMeetTotient_def {U : Type*} [PartialOrder U] [DecidableEq U] [DecidableLE U]
    (S : Finset U) (g : U → ℝ) (x : U) :
    genMeetTotient S g x =
      if x ∈ S then g x - ∑ y ∈ (S.erase x).filter (· ≤ x), genMeetTotient S g y else 0 := by
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, genMeetTotient_eq_sub g hx]
  · rw [ite_eq_right hx, genMeetTotient_of_notMem g hx]

/-- Order-ideal sum identity for `genMeetTotient`: for every `x ∈ S`,
`∑ y ∈ S.filter (· ≤ x), genMeetTotient S g y = g x`. -/
theorem sum_genMeetTotient_filter_le {U : Type*} [PartialOrder U] [DecidableLE U]
    {S : Finset U} (g : U → ℝ) {x : U} (hx : x ∈ S) :
    ∑ y ∈ S.filter (· ≤ x), genMeetTotient S g y = g x := by
  classical
  have hx_mem : x ∈ S.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.filter_erase, genMeetTotient_eq_sub g hx]
  ring


/-! ### Section 2: Poset incidence matrix, linear extension sort, and triangular determinant -/


/-- Rectangular $n \times l$ poset incidence matrix $E = (e_{ij})$ (Section 4, lines 571–577), with
entry `1` if `f j ≤ s i` and `0` otherwise. -/
noncomputable def leRectMatrix (R : Type*) [Zero R] [One R] {U : Type*} [LE U] {n l : ℕ}
    (s : Fin n → U) (f : Fin l → U) : Matrix (Fin n) (Fin l) R := by
  classical
  exact Matrix.of fun i j ↦ if f j ≤ s i then 1 else 0

theorem leRectMatrix_def (R : Type*) [Zero R] [One R] {U : Type*} [LE U] [DecidableLE U]
    {n l : ℕ} (s : Fin n → U) (f : Fin l → U) :
    leRectMatrix R s f = Matrix.of fun i j ↦ if f j ≤ s i then 1 else 0 := by
  ext i j; unfold leRectMatrix; by_cases h : f j ≤ s i <;> simp [h]

@[simp, grind =] theorem leRectMatrix_apply (R : Type*) [Zero R] [One R] {U : Type*} [LE U]
    [DecidableLE U] {n l : ℕ} (s : Fin n → U) (f : Fin l → U) (i : Fin n) (j : Fin l) :
    leRectMatrix R s f i j = if f j ≤ s i then 1 else 0 := by
  rw [leRectMatrix_def]; rfl

/-- `leRectMatrix R s f i j = 1` whenever `f j ≤ s i` (without decidability assumptions). -/
theorem leRectMatrix_eq_one_of_le (R : Type*) [Zero R] [One R] {U : Type*} [LE U] {n l : ℕ}
    {s : Fin n → U} {f : Fin l → U} {i : Fin n} {j : Fin l} (h : f j ≤ s i) :
    leRectMatrix R s f i j = 1 := by
  classical simp [leRectMatrix_apply, h]

/-- `leRectMatrix R s f i j = 0` whenever `¬ f j ≤ s i` (without decidability assumptions). -/
theorem leRectMatrix_eq_zero_of_not_le (R : Type*) [Zero R] [One R] {U : Type*} [LE U] {n l : ℕ}
    {s : Fin n → U} {f : Fin l → U} {i : Fin n} {j : Fin l} (h : ¬ f j ≤ s i) :
    leRectMatrix R s f i j = 0 := by
  classical simp [leRectMatrix_apply, h]

/-- Over `ℝ`, every entry of `leRectMatrix ℝ s f` is nonnegative. -/
theorem leRectMatrix_nonneg {U : Type*} [LE U] {n l : ℕ} (s : Fin n → U) (f : Fin l → U)
    (i : Fin n) (j : Fin l) : 0 ≤ leRectMatrix ℝ s f i j := by
  classical simp only [leRectMatrix_apply]; split_ifs <;> norm_num

private lemma exists_minimal_on_finset {α U : Type*} [Preorder U] {t : Finset α}
    (ht : t.Nonempty) (s : α → U) :
    ∃ x ∈ t, ∀ y ∈ t, s y ≤ s x → s x ≤ s y := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun y hy _ ↦ by rw [Finset.mem_singleton.mp hy]⟩
  | cons a t hat hne ih =>
    obtain ⟨m, hm_mem, hm_min⟩ := ih
    by_cases ham : s a ≤ s m
    · refine ⟨a, Finset.mem_cons_self a t, fun y hy hya ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · exact ham.trans (hm_min y hyt (hya.trans ham))
    · refine ⟨m, Finset.mem_cons_of_mem hm_mem, fun y hy hym ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with rfl | hyt
      · exact absurd hym ham
      · exact hm_min y hyt hym

private def liftSuccPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun a ↦ (σ a).succ)
  invFun := Fin.cases 0 (fun a ↦ (σ.symm a).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

/-- **Topological sort (linear extension) of a finite injective tuple in any poset**: for any
`[PartialOrder U]` and injective `s : Fin n → U`, there exists `σ : Equiv.Perm (Fin n)` such that
`s (σ j) ≤ s (σ i) → j ≤ i` for all `i, j : Fin n`. -/
theorem exists_perm_le_imp_le {U : Type*} [PartialOrder U] {n : ℕ} {s : Fin n → U}
    (hs_inj : Function.Injective s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, s (σ j) ≤ s (σ i) → j ≤ i := by
  induction n with
  | zero => exact ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k₀, _, hk₀_min⟩ := exists_minimal_on_finset (t := Finset.univ)
      ⟨0, Finset.mem_univ 0⟩ s
    let τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
    have hs'_inj : Function.Injective (fun a : Fin n ↦ s (τ₀ a.succ)) :=
      fun a b h ↦ Fin.succ_injective _ (τ₀.injective (hs_inj h))
    obtain ⟨σ', hσ'⟩ := ih hs'_inj
    let σ : Equiv.Perm (Fin (n + 1)) := τ₀ * liftSuccPerm σ'
    refine ⟨σ, fun i j ↦ ?_⟩
    refine Fin.cases ?_ (fun b ↦ ?_) j
    · exact fun _ ↦ Fin.zero_le i
    · refine Fin.cases (fun hb0 ↦ ?_) (fun a hba ↦ ?_) i
      · have h0 : σ 0 = k₀ := by simp [σ, τ₀, liftSuccPerm]
        have hmin := hk₀_min (σ b.succ) (Finset.mem_univ _) (h0 ▸ hb0)
        have heq : σ b.succ = σ 0 := hs_inj (le_antisymm hb0 (h0.symm ▸ hmin))
        exact absurd (σ.injective heq) (Fin.succ_ne_zero b)
      · exact Fin.succ_le_succ_iff.mpr (hσ' a b (by simpa [σ, liftSuccPerm] using hba))

/-- If `s j ≤ s i → j ≤ i` on `Fin n`, then `leRectMatrix R s s` is lower triangular. -/
theorem isLowerTriangular_leRectMatrix_self_of_le_imp_le {R : Type*} [Zero R] [One R]
    {U : Type*} [LE U] {n : ℕ} {s : Fin n → U} (hs_ord : ∀ i j : Fin n, s j ≤ s i → j ≤ i) :
    (leRectMatrix R s s).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij
  exact leRectMatrix_eq_zero_of_not_le R fun hle ↦ not_le_of_gt hij (hs_ord i j hle)

/-- Over any commutative ring `R`, if `s : Fin n → U` in a preorder satisfies
`∀ i j, s j ≤ s i → j ≤ i`, then `leRectMatrix R s s` is unit lower triangular with `det = 1`. -/
theorem det_leRectMatrix_self_of_le_imp_le {R : Type*} [CommRing R] {U : Type*} [Preorder U]
    {n : ℕ} {s : Fin n → U} (hs_ord : ∀ i j : Fin n, s j ≤ s i → j ≤ i) :
    (leRectMatrix R s s).det = 1 := by
  have hup : (leRectMatrix R s s)ᵀ.IsUpperTriangular := fun i j hij ↦
    isLowerTriangular_leRectMatrix_self_of_le_imp_le hs_ord hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  exact Finset.prod_eq_one fun i _ ↦ leRectMatrix_eq_one_of_le R le_rfl

/-- Over any commutative ring `R`, for any injective tuple `s : Fin n → U` in a partially ordered
set `U`, `(leRectMatrix R s s).det = 1`. -/
theorem det_leRectMatrix_self {R : Type*} [CommRing R] {U : Type*} [PartialOrder U] {n : ℕ}
    {s : Fin n → U} (hs_inj : Function.Injective s) :
    (leRectMatrix R s s).det = 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm_le_imp_le hs_inj
  have hsub : (leRectMatrix R s s).submatrix σ σ = leRectMatrix R (s ∘ σ) (s ∘ σ) := by
    classical ext a b; simp
  rw [← Matrix.det_submatrix_equiv_self σ, hsub]
  exact det_leRectMatrix_self_of_le_imp_le hσ

/-- For any injective `s : Fin n → U` in a poset `U` contained in `Set.range f`, the columns of
`leRectMatrix ℝ s f` span `Fin n → ℝ`. -/
theorem span_cols_leRectMatrix_eq_top {U : Type*} [PartialOrder U] {n l : ℕ} {s : Fin n → U}
    (hs_inj : Function.Injective s) {f : Fin l → U} (hsub : ∀ i : Fin n, s i ∈ Set.range f) :
    Submodule.span ℝ (Set.range fun k : Fin l ↦ fun i : Fin n ↦ leRectMatrix ℝ s f i k) = ⊤ := by
  choose g hg using hsub
  let M : Matrix (Fin n) (Fin n) ℝ := leRectMatrix ℝ s s
  have hM_entry (i b : Fin n) : leRectMatrix ℝ s f i (g b) = M i b := by
    classical simp [M, hg b]
  have hM_unit : IsUnit M.det := (det_leRectMatrix_self (R := ℝ) hs_inj) ▸ isUnit_one
  rw [eq_top_iff]; intro v _
  let y : Fin n → ℝ := M⁻¹ *ᵥ v
  have hMy : M *ᵥ y = v := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hv_eq : v = ∑ b : Fin n, y b • (fun i : Fin n ↦ leRectMatrix ℝ s f i (g b)) := by
    funext i
    rw [← congrFun hMy i, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hM_entry, mul_comm]
  rw [hv_eq]
  exact Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ (y b) (Submodule.subset_span ⟨g b, rfl⟩)


/-! ### Section 3: Meet tensors, Theorem 4.4, and Lemma 4.5 -/


/-- **Meet tensor** $\mathcal{T}_{[S]}^g \in \mathbb{R}^{[m, n]}$ (`1 ≤ m`, Definition 4.2) on a
meet semilattice `U` with respect to `g : U → ℝ` and `s : Fin n → U`. -/
def meetTensor {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (g : U → ℝ) (s : Fin n → U) : CubicTensor m n ℝ :=
  fun idx ↦ g ((Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun k ↦ s (idx k))

theorem meetTensor_def {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (g : U → ℝ) (s : Fin n → U) :
    meetTensor hm g s = fun idx ↦
      g ((Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun k ↦ s (idx k)) := by
  rfl

@[simp, grind =] theorem meetTensor_apply {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} (g : U → ℝ) (s : Fin n → U) (idx : Fin m → Fin n) :
    meetTensor hm g s idx =
      g ((Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun k ↦ s (idx k)) := by
  rfl

/-- On a constant multi-index `fun _ ↦ i`, `meetTensor hm g s` evaluates to `g (s i)`. -/
theorem meetTensor_apply_const {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (g : U → ℝ) (s : Fin n → U) (i : Fin n) :
    meetTensor hm g s (fun _ ↦ i) = g (s i) := by
  rw [meetTensor_apply]
  congr 1
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hm⟩))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Every meet tensor `meetTensor hm g s` is symmetric. -/
theorem isSymmetric_meetTensor {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (g : U → ℝ) (s : Fin n → U) : (meetTensor hm g s).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]; intro π idx
  simp only [meetTensor_apply, Function.comp_apply]
  congr 1
  refine le_antisymm (Finset.le_inf' _ _ fun k _ ↦ ?_) (Finset.le_inf' _ _ fun k _ ↦ ?_)
  · simpa using Finset.inf'_le (f := fun t : Fin m ↦ s (idx (π t))) (Finset.mem_univ (π.symm k))
  · exact Finset.inf'_le (f := fun t : Fin m ↦ s (idx t)) (Finset.mem_univ (π k))

/-- Permutation action on `meetTensor`: rearranging `s` by `σ` acts via `allModeMatrixProd`. -/
theorem meetTensor_comp_perm_eq_allModeMatrixProd {U : Type*} [SemilatticeInf U] {m : ℕ}
    (hm : 1 ≤ m) {n : ℕ} (g : U → ℝ) (s : Fin n → U) (σ : Equiv.Perm (Fin n)) :
    meetTensor hm g (s ∘ σ) =
      (meetTensor hm g s).allModeMatrixProd (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) := by
  funext idx; rw [allModeMatrixProd_permMatrix_apply]; rfl

/-- Shao `genProd` form of permutation congruence for `meetTensor` (`1 ≤ m`). -/
theorem meetTensor_comp_perm_eq_genProd {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} (g : U → ℝ) (s : Fin n → U) (σ : Equiv.Perm (Fin n)) :
    meetTensor hm g (s ∘ σ) =
      castOrder (by omega)
        (((ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)).genProd
          (meetTensor hm g s)).genProd
          (ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
  rw [meetTensor_comp_perm_eq_allModeMatrixProd, allModeMatrixProd_eq_genProd hm]

/-- `meetTensor hm g (s ∘ σ)` is permutationally congruent to `meetTensor hm g s`. -/
theorem isPermCongruent_meetTensor_comp_perm {U : Type*} [SemilatticeInf U] {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} (g : U → ℝ) (s : Fin n → U) (σ : Equiv.Perm (Fin n)) :
    (meetTensor hm g s).IsPermCongruent (meetTensor hm g (s ∘ σ)) :=
  ⟨σ, meetTensor_comp_perm_eq_allModeMatrixProd hm g s σ⟩

private lemma symOuterPow_col_leRectMatrix {U : Type*} [SemilatticeInf U] [DecidableLE U]
    {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → U) (f : Fin l → U) (k : Fin l)
    (idx : Fin m → Fin n) :
    symOuterPow m (fun i ↦ leRectMatrix ℝ s f i k) idx =
      if f k ≤ (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun t ↦ s (idx t))
      then 1 else 0 := by
  simp only [symOuterPow_apply, leRectMatrix_apply]
  split_ifs with hall
  · exact Finset.prod_eq_one fun t _ ↦ ite_eq_left
      ((Finset.le_inf'_iff _ _).mp hall t (Finset.mem_univ t))
  · have ⟨t, ht⟩ : ∃ t : Fin m, ¬ f k ≤ s (idx t) := by
      by_contra hall'; push Not at hall'
      exact hall (Finset.le_inf' _ _ fun t _ ↦ hall' t)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

/-- **Theorem 4.4**: outer-power decomposition of `meetTensor hm g s` over any
meet-closed finite subset `F = Finset.univ.map ⟨f, hf_inj⟩` containing the entries of `s`. -/
theorem meetTensor_eq_sum_genMeetTotient_symOuterPow {U : Type*} [SemilatticeInf U]
    {m n l : ℕ} (hm : 1 ≤ m) (g : U → ℝ) (s : Fin n → U) {f : Fin l → U}
    (hf_inj : Function.Injective f) (hF : IsMeetClosed (Finset.univ.map ⟨f, hf_inj⟩))
    (hsub : ∀ i : Fin n, s i ∈ Set.range f) :
    meetTensor hm g s = ∑ k : Fin l,
      genMeetTotient (Finset.univ.map ⟨f, hf_inj⟩) g (f k) •
        symOuterPow m (fun i ↦ leRectMatrix ℝ s f i k) := by
  classical
  let F : Finset U := Finset.univ.map ⟨f, hf_inj⟩
  funext idx
  let w₀ : U := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t ↦ s (idx t)
  have hw₀_mem : w₀ ∈ F := by
    refine hF.inf'_mem ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t _ ↦ ?_
    obtain ⟨k, hk⟩ := hsub (idx t)
    exact hk ▸ Finset.mem_map_of_mem ⟨f, hf_inj⟩ (Finset.mem_univ k)
  simp only [meetTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    symOuterPow_col_leRectMatrix hm, mul_ite, mul_one, mul_zero]
  change g w₀ = ∑ k : Fin l, if f k ≤ w₀ then genMeetTotient F g (f k) else 0
  have hfilt : F.filter (· ≤ w₀) =
      (Finset.univ.filter fun k : Fin l ↦ f k ≤ w₀).map ⟨f, hf_inj⟩ := by
    ext u; simp only [F, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨k, hk⟩, hu⟩ ↦ ⟨k, hk ▸ hu, hk⟩, fun ⟨k, hk, hfk⟩ ↦ ⟨⟨k, hfk⟩, hfk ▸ hk⟩⟩
  rw [← Finset.sum_filter]
  have hsum : (∑ u ∈ F.filter (· ≤ w₀), genMeetTotient F g u) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin l ↦ f k ≤ w₀), genMeetTotient F g (f k) := by
    rw [hfilt, Finset.sum_map]; rfl
  rw [← hsum]
  exact (sum_genMeetTotient_filter_le g hw₀_mem).symm

/-- **Lemma 4.5 (`\label{lma:factmtnsr}`, `rectAllModeProd` form)**: rectangular all-mode product
factorization of `meetTensor hm g s` (`1 ≤ m`). -/
theorem meetTensor_eq_rectAllModeProd_diagonal {U : Type*} [SemilatticeInf U] {m n l : ℕ}
    (hm : 1 ≤ m) (g : U → ℝ) (s : Fin n → U) {f : Fin l → U} (hf_inj : Function.Injective f)
    (hF : IsMeetClosed (Finset.univ.map ⟨f, hf_inj⟩)) (hsub : ∀ i : Fin n, s i ∈ Set.range f) :
    meetTensor hm g s =
      (diagonal (m := m)
        (fun k : Fin l ↦ genMeetTotient (Finset.univ.map ⟨f, hf_inj⟩) g (f k))).rectAllModeProd
        (leRectMatrix ℝ s f) := by
  funext idx
  rw [rectAllModeProd_diagonal_apply hm,
    meetTensor_eq_sum_genMeetTotient_symOuterPow hm g s hf_inj hF hsub]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symOuterPow_apply]

/-- **Lemma 4.5 (`\label{lma:factmtnsr}`, sequential mode-product form)**:
`meetTensor hm g s = D ×_1 E ×_2 ⋯ ×_m E`. -/
theorem meetTensor_eq_seqRectModeProd_diagonal {U : Type*} [SemilatticeInf U] {m n l : ℕ}
    (hm : 1 ≤ m) (g : U → ℝ) (s : Fin n → U) {f : Fin l → U} (hf_inj : Function.Injective f)
    (hF : IsMeetClosed (Finset.univ.map ⟨f, hf_inj⟩)) (hsub : ∀ i : Fin n, s i ∈ Set.range f) :
    meetTensor hm g s =
      (diagonal (m := m)
        (fun k : Fin l ↦ genMeetTotient (Finset.univ.map ⟨f, hf_inj⟩) g (f k))).seqRectModeProd
        (leRectMatrix ℝ s f) := by
  rw [seqRectModeProd_eq_rectAllModeProd]
  exact meetTensor_eq_rectAllModeProd_diagonal hm g s hf_inj hF hsub

/-- Square Shao `genProd` factorization `meetTensor hm g s = E · D_{Ψ_{S, g}} · Eᵀ` when `s` is an
injective enumeration of a meet-closed set (`1 ≤ m`, readying Theorem 4.6
`\label{thm:detmtnsr}`). -/
theorem meetTensor_eq_genProd_diagonal {U : Type*} [SemilatticeInf U] {m n : ℕ} (hm : 1 ≤ m)
    (g : U → ℝ) {s : Fin n → U} (hs_inj : Function.Injective s)
    (hS : IsMeetClosed (Finset.univ.map ⟨s, hs_inj⟩)) :
    meetTensor hm g s =
      castOrder (by omega)
        (((ofMatrix (leRectMatrix ℝ s s)).genProd
          (diagonal (m := m)
            (fun i : Fin n ↦ genMeetTotient (Finset.univ.map ⟨s, hs_inj⟩) g (s i)))).genProd
          (ofMatrix (leRectMatrix ℝ s s)ᵀ)) := by
  rw [← allModeMatrixProd_eq_genProd hm, ← rectAllModeProd_eq_allModeMatrixProd]
  exact meetTensor_eq_rectAllModeProd_diagonal hm g s hs_inj hS fun i ↦ ⟨i, rfl⟩


/-! ### Section 4: Specialization bridge to `(ℕ+, ∣)` and non-linear `(Finset ℕ, ∩)` witness -/

/-- Type synonym of `PNat` (`ℕ+`) equipped with the divisibility partial order `a ∣ b` and greatest
common divisor meet. -/
@[expose] def DivisibilityPosNat : Type := PNat

namespace DivisibilityPosNat

/-- Underlying positive integer of an element of `DivisibilityPosNat`. -/
@[expose] def toPNat (x : DivisibilityPosNat) : PNat := x

/-- Construct an element of `DivisibilityPosNat` from `k : ℕ` and `hk : 0 < k`. -/
@[expose] def ofNatPos (k : ℕ) (hk : 0 < k) : DivisibilityPosNat := (⟨k, hk⟩ : PNat)

@[simp, grind =] theorem val_ofNatPos (k : ℕ) (hk : 0 < k) :
    (ofNatPos k hk).toPNat.val = k := rfl

instance instSemilatticeInf : SemilatticeInf DivisibilityPosNat where
  le a b := a.toPNat.val ∣ b.toPNat.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm _ _ hab hba := Subtype.ext (Nat.dvd_antisymm hab hba)
  inf a b := ofNatPos (a.toPNat.val.gcd b.toPNat.val) (Nat.gcd_pos_of_pos_left _ a.toPNat.2)
  inf_le_left a b := Nat.gcd_dvd_left a.toPNat.val b.toPNat.val
  inf_le_right a b := Nat.gcd_dvd_right a.toPNat.val b.toPNat.val
  le_inf _ _ _ hab hac := Nat.dvd_gcd hab hac

@[simp, grind =] theorem le_iff_dvd (a b : DivisibilityPosNat) :
    a ≤ b ↔ a.toPNat.val ∣ b.toPNat.val := Iff.rfl

@[simp, grind =] theorem val_inf (a b : DivisibilityPosNat) :
    (a ⊓ b).toPNat.val = a.toPNat.val.gcd b.toPNat.val := rfl

end DivisibilityPosNat


/-- Specialization bridge: on the divisibility meet semilattice `DivisibilityPosNat`,
`meetTensor hm (fun x ↦ (x.toPNat.val : ℝ))` recovers `gcdTensor m s` (`1 ≤ m`). -/
theorem meetTensor_divisibilityPosNat_eq_gcdTensor {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_pos : ∀ i, 0 < s i) :
    meetTensor hm (fun x : DivisibilityPosNat ↦ (x.toPNat.val : ℝ))
        (fun i ↦ DivisibilityPosNat.ofNatPos (s i) (hs_pos i)) =
      gcdTensor m s := by
  funext idx
  rw [meetTensor_apply, gcdTensor_apply]
  congr 1
  let u := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun k ↦ DivisibilityPosNat.ofNatPos (s (idx k)) (hs_pos (idx k))
  change u.toPNat.val = natGcdTensor m s idx
  refine Nat.dvd_antisymm (dvd_natGcdTensor_iff.mpr fun k ↦ ?_) ?_
  · exact (DivisibilityPosNat.le_iff_dvd u _).mp (Finset.inf'_le _ (Finset.mem_univ k))
  · have hpos : 0 < natGcdTensor m s idx := natGcdTensor_pos hm hs_pos idx
    have hle : DivisibilityPosNat.ofNatPos (natGcdTensor m s idx) hpos ≤ u :=
      Finset.le_inf' _ _ fun k _ ↦ natGcdTensor_dvd s idx k
    exact hle

/-- Intended-domain joint non-vacuity witness on the **infinite, non-linear, top-free** meet
semilattice `(Finset ℕ, ∩)`: `s = ![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ` has incomparable
elements `{0}` and `{1}`, is meet-closed, and satisfies both Theorem 4.4 and Lemma 4.5. -/
theorem meetTensor_finset_inter_witness :
    let s : Fin 4 → Finset ℕ := ![∅, {0}, {1}, {0, 1}]
    let g : Finset ℕ → ℝ := fun A ↦ (A.card : ℝ)
    (¬ s 1 ≤ s 2 ∧ ¬ s 2 ≤ s 1) ∧
      ∃ hs_inj : Function.Injective s,
        IsMeetClosed (Finset.univ.map ⟨s, hs_inj⟩) ∧
          meetTensor (by decide : 1 ≤ 3) g s =
            (diagonal (m := 3) (fun k : Fin 4 ↦
              genMeetTotient (Finset.univ.map ⟨s, hs_inj⟩) g (s k))).seqRectModeProd
              (leRectMatrix ℝ s s) := by
  dsimp only
  have hincomp : ¬ (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ) 1 ≤
      (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ) 2 ∧
      ¬ (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ) 2 ≤
      (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ) 1 := by decide
  have hs_inj : Function.Injective (![∅, {0}, {1}, {0, 1}] : Fin 4 → Finset ℕ) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hmc : IsMeetClosed (Finset.univ.map ⟨![∅, {0}, {1}, {0, 1}], hs_inj⟩) := by
    intro x hx y hy
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hy ⊢
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  exact ⟨hincomp, hs_inj, hmc,
    meetTensor_eq_seqRectModeProd_diagonal (by decide) _ _ hs_inj hmc fun i ↦ ⟨i, rfl⟩⟩


end Papers.arxiv_2506_24053
