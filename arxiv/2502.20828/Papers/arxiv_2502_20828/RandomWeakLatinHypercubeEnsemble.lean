module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2502_20828.WeakLatinHypercube
import Mathlib.Data.Finset.Pi
import Mathlib.GroupTheory.Perm.Fin

/-!
# Random Weak Latin Hypercube Ensembles and Two-Point Distribution

Finite ensembles of weak $M$-Latin hypercubes and functional weak $M$-Latin hypercubes in
$\{0, \dots, M-1\}^d$, the coordinatewise permutation action
$(\sigma_1(m_1), \dots, \sigma_d(m_d))$, and the exact two-point value marginal distribution
$\mathbb{P}_{\mathbf{m}, \mathbf{n}}(p, q)$ in terms of the Hamming distance
$\delta(\mathbf{m}, \mathbf{n})$.

## Main declarations

* `Papers.arxiv_2502_20828.weakLHFinset`, `Papers.arxiv_2502_20828.weakLHFuncFinset`,
  `Papers.arxiv_2502_20828.permWeakLH`, `Papers.arxiv_2502_20828.permWeakLHFun`:
  finite ensembles of $d$-dimensional weak $M$-Latin hypercubes and functional graphs, and the
  coordinatewise permutation action.
* `Papers.arxiv_2502_20828.hammingPairProb`, `Papers.arxiv_2502_20828.weakLHPairProb`,
  `Papers.arxiv_2502_20828.permWeakLHPairProb`,
  `Papers.arxiv_2502_20828.card_exactDiffSlice_weakLHFun`,
  `Papers.arxiv_2502_20828.permWeakLHPairProb_eq_hammingPairProb`,
  `Papers.arxiv_2502_20828.weakLHPairProb_eq_hammingPairProb`:
  exact two-point value distribution in terms of the Hamming distance $\delta(\mathbf{m},
  \mathbf{n})$.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`, Section 4):
  - `\label{lem:probability_distribution}` (`lines 1081-1117`): `hammingPairProb`,
    `weakLHPairProb`, `permWeakLHPairProb`, `card_exactDiffSlice_weakLHFun`,
    `permWeakLHPairProb_eq_hammingPairProb`, `weakLHPairProb_eq_hammingPairProb`.
  - Coordinate-permutation action (`lines 1173-1183`): `permWeakLH`, `permWeakLHFun`,
    `isWeakLatinHypercube_permWeakLH`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open NumberTheory.Discrepancy
open scoped BigOperators

/-! ### 1. Finite Ensembles and Coordinate-Permutation Action -/

/-- Finite ensemble $\mathcal{L}_{d, M}$ of all $d$-dimensional weak $M$-Latin hypercubes in
$\{0, \dots, M-1\}^d$. -/
noncomputable def weakLHFinset (d M : ℕ) : Finset (Finset (Fin d → Fin M)) := by
  classical exact Finset.univ.filter IsWeakLatinHypercube

theorem weakLHFinset_def (d M : ℕ) [DecidablePred (IsWeakLatinHypercube (d := d) (M := M))] :
    weakLHFinset d M = Finset.univ.filter IsWeakLatinHypercube := by
  unfold weakLHFinset
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

@[simp, grind =] theorem mem_weakLHFinset {d M : ℕ} {H : Finset (Fin d → Fin M)} :
    H ∈ weakLHFinset d M ↔ IsWeakLatinHypercube H := by
  classical simp [weakLHFinset_def]

/-- Finite ensemble of all functional weak $M$-Latin hypercubes
$F : \{0, \dots, M-1\}^{d-1} \to \{0, \dots, M-1\}$. -/
noncomputable def weakLHFuncFinset (d M : ℕ) : Finset ((Fin (d - 1) → Fin M) → Fin M) := by
  classical exact Finset.univ.filter IsWeakLatinHypercubeFun

theorem weakLHFuncFinset_def (d M : ℕ)
    [DecidablePred (IsWeakLatinHypercubeFun (d := d) (M := M))] :
    weakLHFuncFinset d M = Finset.univ.filter IsWeakLatinHypercubeFun := by
  unfold weakLHFuncFinset
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

@[simp, grind =] theorem mem_weakLHFuncFinset {d M : ℕ}
    {F : (Fin (d - 1) → Fin M) → Fin M} :
    F ∈ weakLHFuncFinset d M ↔ IsWeakLatinHypercubeFun F := by
  classical simp [weakLHFuncFinset_def]

/-- For $M \ge 1$, the ensemble `weakLHFuncFinset d M` is nonempty. -/
theorem weakLHFuncFinset_nonempty {d M : ℕ} (hM : 1 ≤ M) :
    (weakLHFuncFinset d M).Nonempty :=
  ⟨cyclicWeakLHFn hM ⟨0, hM⟩,
    mem_weakLHFuncFinset.mpr (isWeakLatinHypercubeFun_cyclicWeakLHFn hM _)⟩

/-- For $d \ge 1$ and $M \ge 1$, the ensemble `weakLHFinset d M` is nonempty. -/
theorem weakLHFinset_nonempty {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) : (weakLHFinset d M).Nonempty :=
  ⟨cyclicWeakLH hd hM ⟨0, hM⟩, mem_weakLHFinset.mpr (isWeakLatinHypercube_cyclicWeakLH hd hM _)⟩

/-- For $M \ge 1$, the cardinality of `weakLHFuncFinset d M` is positive. -/
theorem card_weakLHFuncFinset_pos {d M : ℕ} (hM : 1 ≤ M) : 0 < (weakLHFuncFinset d M).card :=
  Finset.card_pos.mpr (weakLHFuncFinset_nonempty hM)

/-- For $d \ge 1$ and $M \ge 1$, the cardinality of `weakLHFinset d M` is positive. -/
theorem card_weakLHFinset_pos {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) : 0 < (weakLHFinset d M).card :=
  Finset.card_pos.mpr (weakLHFinset_nonempty hd hM)

/-- For $d \ge 1$, `weakLHFinset d M` and `weakLHFuncFinset d M` have equal cardinality via the
graph bijection `weakLHEquivFun`. -/
theorem card_weakLHFinset_eq_card_weakLHFuncFinset {d M : ℕ} (hd : 1 ≤ d) :
    (weakLHFinset d M).card = (weakLHFuncFinset d M).card := by
  classical
  refine Finset.card_bij (fun H hH ↦ ((weakLHEquivFun hd).symm ⟨H, mem_weakLHFinset.mp hH⟩).1)
    (fun H hH ↦ mem_weakLHFuncFinset.mpr ((weakLHEquivFun hd).symm ⟨H, mem_weakLHFinset.mp hH⟩).2)
    (fun _ _ _ _ hEq ↦
      congrArg Subtype.val ((weakLHEquivFun hd).symm.injective (Subtype.ext hEq)))
    (fun F hF ↦ ⟨weakLHGraph hd F,
      mem_weakLHFinset.mpr (isWeakLatinHypercube_weakLHGraph hd (mem_weakLHFuncFinset.mp hF)),
      congrArg Subtype.val ((weakLHEquivFun hd).left_inv ⟨F, mem_weakLHFuncFinset.mp hF⟩)⟩)

/-- Summing over `weakLHFinset d M` agrees with summing over `weakLHFuncFinset d M` via
`weakLHGraph`. -/
theorem sum_weakLHFinset_eq_sum_weakLHFuncFinset {d M : ℕ} (hd : 1 ≤ d)
    {α : Type*} [AddCommMonoid α] (f : Finset (Fin d → Fin M) → α) :
    ∑ H ∈ weakLHFinset d M, f H = ∑ F ∈ weakLHFuncFinset d M, f (weakLHGraph hd F) := by
  classical
  refine (Finset.sum_bij (fun F _ ↦ weakLHGraph hd F)
    (fun F hF ↦ mem_weakLHFinset.mpr
      (isWeakLatinHypercube_weakLHGraph hd (mem_weakLHFuncFinset.mp hF)))
    (fun F₁ hF₁ F₂ hF₂ hEq ↦ congrArg Subtype.val ((weakLHEquivFun hd).injective (Subtype.ext
      (show (weakLHEquivFun hd ⟨F₁, mem_weakLHFuncFinset.mp hF₁⟩).1 =
        (weakLHEquivFun hd ⟨F₂, mem_weakLHFuncFinset.mp hF₂⟩).1 from hEq))))
    (fun H hH ↦ let F := (weakLHEquivFun hd).symm ⟨H, mem_weakLHFinset.mp hH⟩
      ⟨F.1, mem_weakLHFuncFinset.mpr F.2,
        congrArg Subtype.val ((weakLHEquivFun hd).right_inv ⟨H, mem_weakLHFinset.mp hH⟩)⟩)
    (fun _ _ ↦ rfl)).symm

/-- Coordinatewise permutation action $(\sigma_1(m_1), \dots, \sigma_d(m_d))$ on subsets
$\mathcal{H} \subseteq \{0, \dots, M-1\}^d$. -/
def permWeakLH {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M))
    (H : Finset (Fin d → Fin M)) : Finset (Fin d → Fin M) :=
  H.image (fun m k ↦ σ k (m k))

theorem permWeakLH_def {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M))
    (H : Finset (Fin d → Fin M)) :
    permWeakLH σ H = H.image (fun m k ↦ σ k (m k)) := rfl

@[simp, grind =] theorem mem_permWeakLH {d M : ℕ} {σ : Fin d → Equiv.Perm (Fin M)}
    {H : Finset (Fin d → Fin M)} {m : Fin d → Fin M} :
    m ∈ permWeakLH σ H ↔ (fun k ↦ (σ k).symm (m k)) ∈ H := by
  rw [permWeakLH_def, Finset.mem_image]
  exact ⟨fun ⟨m', hm', h⟩ ↦ by subst h; simpa using hm',
    fun hm ↦ ⟨fun k ↦ (σ k).symm (m k), hm, funext fun k ↦ (σ k).apply_symm_apply (m k)⟩⟩

@[simp] theorem permWeakLH_one {d M : ℕ} (H : Finset (Fin d → Fin M)) :
    permWeakLH 1 H = H := by ext m; simp [Equiv.Perm.one_def]

theorem permWeakLH_mul {d M : ℕ} (σ₁ σ₂ : Fin d → Equiv.Perm (Fin M))
    (H : Finset (Fin d → Fin M)) :
    permWeakLH (σ₁ * σ₂) H = permWeakLH σ₁ (permWeakLH σ₂ H) := by ext m; simp [Equiv.Perm.mul_def]

theorem permWeakLH_injective {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M)) :
    Function.Injective (permWeakLH σ) :=
  fun _ _ h ↦ by simpa [← permWeakLH_mul] using congrArg (permWeakLH σ⁻¹) h

@[simp] theorem card_permWeakLH {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M))
    (H : Finset (Fin d → Fin M)) :
    (permWeakLH σ H).card = H.card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ funext fun k ↦ (σ k).injective (congrFun h k)

/-- Coordinatewise permutations preserve `IsWeakLatinHypercube`. -/
theorem isWeakLatinHypercube_permWeakLH {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M))
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    IsWeakLatinHypercube (permWeakLH σ H) := by
  intro R
  let R' : TorusRow d M := ⟨R.1, fun i ↦ (σ i.1).symm (R.2 i)⟩
  rcases hH R' with ⟨t₀, ht₀, huniq⟩
  have hmem_iff (t : Fin M) :
      torusRowCoordPoint R t ∈ permWeakLH σ H ↔ torusRowCoordPoint R' ((σ R.1).symm t) ∈ H := by
    rw [mem_permWeakLH]
    suffices (fun k ↦ (σ k).symm (torusRowCoordPoint R t k)) =
        torusRowCoordPoint R' ((σ R.1).symm t) by rw [this]
    funext k; by_cases hk : k = R.1 <;> simp [torusRowCoordPoint_apply, R', hk]
  exact ⟨σ R.1 t₀, by dsimp only; rw [hmem_iff, Equiv.symm_apply_apply]; exact ht₀,
    fun t ht ↦ (Equiv.symm_apply_eq (σ R.1)).mp (huniq _ ((hmem_iff t).mp ht))⟩

/-- Equivalence characterization of `IsWeakLatinHypercube` under `permWeakLH`. -/
theorem isWeakLatinHypercube_permWeakLH_iff {d M : ℕ}
    (σ : Fin d → Equiv.Perm (Fin M)) (H : Finset (Fin d → Fin M)) :
    IsWeakLatinHypercube (permWeakLH σ H) ↔ IsWeakLatinHypercube H :=
  ⟨fun h ↦ by simpa [← permWeakLH_mul] using isWeakLatinHypercube_permWeakLH σ⁻¹ h,
    isWeakLatinHypercube_permWeakLH σ⟩

/-- Summing any function over `weakLHFinset d M` is invariant under `permWeakLH σ`. -/
theorem sum_weakLHFinset_permWeakLH {d M : ℕ} (σ : Fin d → Equiv.Perm (Fin M))
    {α : Type*} [AddCommMonoid α] (f : Finset (Fin d → Fin M) → α) :
    ∑ H ∈ weakLHFinset d M, f (permWeakLH σ H) = ∑ H ∈ weakLHFinset d M, f H :=
  Finset.sum_bij (fun H _ ↦ permWeakLH σ H)
    (fun _ hH ↦ mem_weakLHFinset.mpr (isWeakLatinHypercube_permWeakLH σ (mem_weakLHFinset.mp hH)))
    (fun _ _ _ _ h ↦ permWeakLH_injective σ h)
    (fun H hH ↦ ⟨permWeakLH σ⁻¹ H,
      mem_weakLHFinset.mpr (isWeakLatinHypercube_permWeakLH σ⁻¹ (mem_weakLHFinset.mp hH)),
      by simp [← permWeakLH_mul]⟩)
    (fun _ _ ↦ rfl)

/-- Coordinatewise permutation action on functional weak $M$-Latin hypercubes:
$(\tau, \pi) \cdot F(u) = \pi(F(\tau_0^{-1}(u_0), \dots, \tau_{d-2}^{-1}(u_{d-2})))$. -/
def permWeakLHFun {d M : ℕ} (τ : Fin (d - 1) → Equiv.Perm (Fin M)) (π : Equiv.Perm (Fin M))
    (F : (Fin (d - 1) → Fin M) → Fin M) (u : Fin (d - 1) → Fin M) : Fin M :=
  π (F (fun i ↦ (τ i).symm (u i)))

theorem permWeakLHFun_def {d M : ℕ} (τ : Fin (d - 1) → Equiv.Perm (Fin M))
    (π : Equiv.Perm (Fin M)) (F : (Fin (d - 1) → Fin M) → Fin M) :
    permWeakLHFun τ π F = fun u ↦ π (F (fun i ↦ (τ i).symm (u i))) := rfl

@[simp, grind =] theorem permWeakLHFun_apply {d M : ℕ} (τ : Fin (d - 1) → Equiv.Perm (Fin M))
    (π : Equiv.Perm (Fin M)) (F : (Fin (d - 1) → Fin M) → Fin M) (u : Fin (d - 1) → Fin M) :
    permWeakLHFun τ π F u = π (F (fun i ↦ (τ i).symm (u i))) := rfl

/-- Coordinatewise permutations preserve `IsWeakLatinHypercubeFun`. -/
theorem isWeakLatinHypercubeFun_permWeakLHFun {d M : ℕ}
    (τ : Fin (d - 1) → Equiv.Perm (Fin M)) (π : Equiv.Perm (Fin M))
    {F : (Fin (d - 1) → Fin M) → Fin M} (hF : IsWeakLatinHypercubeFun F) :
    IsWeakLatinHypercubeFun (permWeakLHFun τ π F) := by
  intro u j
  let u' : Fin (d - 1) → Fin M := fun i ↦ (τ i).symm (u i)
  have hfun : (fun t : Fin M ↦ permWeakLHFun τ π F (Function.update u j t)) =
      π ∘ (fun s : Fin M ↦ F (Function.update u' j s)) ∘ (τ j).symm := by
    funext t; simp only [Function.comp_apply, permWeakLHFun_apply]; congr 2
    funext i; by_cases hi : i = j <;> simp [u', hi]
  rw [hfun]
  exact π.bijective.comp ((hF u' j).comp (τ j).symm.bijective)

/-- Compatibility between `permWeakLH` and `weakLHGraph`. -/
theorem permWeakLH_weakLHGraph {d M : ℕ} (hd : 1 ≤ d) (σ : Fin d → Equiv.Perm (Fin M))
    (F : (Fin (d - 1) → Fin M) → Fin M) :
    permWeakLH σ (weakLHGraph hd F) =
      weakLHGraph hd
        (permWeakLHFun (fun j ↦ σ (j.castSucc.cast (Nat.sub_add_cancel hd)))
          (σ ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd))) F) := by
  ext m; rw [mem_permWeakLH, mem_weakLHGraph, mem_weakLHGraph]
  simp only [permWeakLHFun_apply, Equiv.symm_apply_eq]; rfl

/-- Splitting equivalence between `(Fin d → Equiv.Perm (Fin M))` and
`(Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)` for `1 ≤ d`. -/
def permSplitEquiv {d M : ℕ} (hd : 1 ≤ d) :
    (Fin d → Equiv.Perm (Fin M)) ≃
      (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M) where
  toFun σ := (fun j ↦ σ (j.castSucc.cast (Nat.sub_add_cancel hd)),
    σ ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)))
  invFun p i := Fin.snoc (α := fun _ ↦ Equiv.Perm (Fin M)) p.1 p.2
    (i.cast (Nat.sub_add_cancel hd).symm)
  left_inv σ := funext fun i ↦ by
    dsimp only
    by_cases hi : i.1 < d - 1
    · have heq : i.cast (Nat.sub_add_cancel hd).symm = (⟨i.1, hi⟩ : Fin (d - 1)).castSucc :=
        Fin.ext rfl
      rw [heq, Fin.snoc_castSucc]; rfl
    · have hlt := i.isLt
      have heq : i.cast (Nat.sub_add_cancel hd).symm = Fin.last (d - 1) :=
        Fin.ext (by change i.1 = d - 1; omega)
      rw [heq, Fin.snoc_last]; exact congrArg σ (Fin.ext (by simp; omega))
  right_inv p := Prod.ext
    (funext fun j ↦ by
      dsimp only
      have heq : ((j.castSucc.cast (Nat.sub_add_cancel hd)).cast (Nat.sub_add_cancel hd).symm) =
          j.castSucc := Fin.ext rfl
      rw [heq, Fin.snoc_castSucc])
    (by
      dsimp only
      have heq : (((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)).cast
          (Nat.sub_add_cancel hd).symm) = Fin.last (d - 1) := Fin.ext rfl
      rw [heq, Fin.snoc_last])

theorem permSplitEquiv_def {d M : ℕ} (hd : 1 ≤ d) (σ : Fin d → Equiv.Perm (Fin M)) :
    permSplitEquiv hd σ =
      (fun j ↦ σ (j.castSucc.cast (Nat.sub_add_cancel hd)),
        σ ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd))) := rfl

private lemma sub_one_ne_zero_of_two_le {M : ℕ} (hM : 2 ≤ M) : (M : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

/-! ### 2. Two-Point Hamming-Distance Marginal Distribution -/

/-- Exact two-point value probability $\mathbb{P}_\delta(p, q)$ as a function of the alphabet size
`M`, Hamming distance `δ`, and values `p, q : Fin M`. Uses integer powers `zpow` so that `δ = 0`
evaluates to $1 / M$ when `p = q` and $0$ when `p ≠ q` (for $M \ge 2$). -/
noncomputable def hammingPairProb (M δ : ℕ) (p q : Fin M) : ℝ :=
  if p = q then
    (((M : ℝ) - 1) ^ ((δ : ℤ) - 1) - (-1 : ℝ) ^ ((δ : ℤ) - 1)) /
      ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ ((δ : ℤ) - 1))
  else
    (((M : ℝ) - 1) ^ δ - (-1 : ℝ) ^ δ) / ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ)

theorem hammingPairProb_def (M δ : ℕ) (p q : Fin M) :
    hammingPairProb M δ p q =
      if p = q then
        (((M : ℝ) - 1) ^ ((δ : ℤ) - 1) - (-1 : ℝ) ^ ((δ : ℤ) - 1)) /
          ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ ((δ : ℤ) - 1))
      else
        (((M : ℝ) - 1) ^ δ - (-1 : ℝ) ^ δ) / ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ) := rfl

theorem hammingPairProb_apply_eq {M : ℕ} (δ : ℕ) (p : Fin M) :
    hammingPairProb M δ p p =
      (((M : ℝ) - 1) ^ ((δ : ℤ) - 1) - (-1 : ℝ) ^ ((δ : ℤ) - 1)) /
        ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ ((δ : ℤ) - 1)) := by
  simp [hammingPairProb_def]

theorem hammingPairProb_apply_ne {M : ℕ} (δ : ℕ) {p q : Fin M} (hpq : p ≠ q) :
    hammingPairProb M δ p q =
      (((M : ℝ) - 1) ^ δ - (-1 : ℝ) ^ δ) / ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ) := by
  simp [hammingPairProb_def, hpq]

/-- Polynomial-power rewriting of `hammingPairProb` without negative integer powers (valid for all
`δ : ℕ` whenever $M \ge 2$). -/
theorem hammingPairProb_eq_natPow {M : ℕ} (hM : 2 ≤ M) (δ : ℕ) (p q : Fin M) :
    hammingPairProb M δ p q =
      if p = q then
        (((M : ℝ) - 1) ^ δ + ((M : ℝ) - 1) * (-1 : ℝ) ^ δ) /
          ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ)
      else
        (((M : ℝ) - 1) ^ δ - (-1 : ℝ) ^ δ) / ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ δ) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [hammingPairProb_def]
  split_ifs with hpq
  · rw [zpow_sub₀ hM1, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
      zpow_one, zpow_one]
    field_simp [hM1, hM0]; ring
  · rfl

/-- Uniform two-point probability $\mathbb{P}_{\mathbf{m}, \mathbf{n}}(p, q) =
|\{F \in \mathcal{L}_{d,M} : (F(\mathbf{m}), F(\mathbf{n})) = (p, q)\}| / |\mathcal{L}_{d,M}|$. -/
noncomputable def weakLHPairProb {d M : ℕ} (m n : Fin (d - 1) → Fin M) (p q : Fin M) : ℝ := by
  classical exact
    (((weakLHFuncFinset d M).filter fun F ↦ F m = p ∧ F n = q).card : ℝ) /
      ((weakLHFuncFinset d M).card : ℝ)

theorem weakLHPairProb_def {d M : ℕ} (m n : Fin (d - 1) → Fin M) (p q : Fin M) :
    weakLHPairProb m n p q =
      (((weakLHFuncFinset d M).filter fun F ↦ F m = p ∧ F n = q).card : ℝ) /
        ((weakLHFuncFinset d M).card : ℝ) := by
  classical unfold weakLHPairProb; convert rfl

/-- Equivalence of `weakLHPairProb` with counting weak $M$-Latin hypercubes `H ∈ weakLHFinset d M`
containing `(m, p)` and `(n, q)`. -/
theorem weakLHPairProb_eq_card_weakLHFinset {d M : ℕ} (hd : 1 ≤ d)
    (m n : Fin (d - 1) → Fin M) (p q : Fin M) :
    weakLHPairProb m n p q =
      (((weakLHFinset d M).filter fun H ↦
          (fun i : Fin d ↦ Fin.snoc (α := fun _ ↦ Fin M) m p
            (i.cast (Nat.sub_add_cancel hd).symm)) ∈ H ∧
          (fun i : Fin d ↦ Fin.snoc (α := fun _ ↦ Fin M) n q
            (i.cast (Nat.sub_add_cancel hd).symm)) ∈ H).card : ℝ) /
        ((weakLHFinset d M).card : ℝ) := by
  classical
  rw [weakLHPairProb_def, card_weakLHFinset_eq_card_weakLHFuncFinset hd]
  congr 2
  refine Finset.card_bij (fun F _ ↦ weakLHGraph hd F) (fun F hF ↦ ?_)
    (fun F₁ hF₁ F₂ hF₂ hEq ↦ congrArg Subtype.val ((weakLHEquivFun hd).injective (Subtype.ext
      (show (weakLHEquivFun hd ⟨F₁, mem_weakLHFuncFinset.mp (Finset.mem_filter.mp hF₁).1⟩).1 =
        (weakLHEquivFun hd ⟨F₂, mem_weakLHFuncFinset.mp (Finset.mem_filter.mp hF₂).1⟩).1
        from hEq)))) (fun H hH ↦ ?_)
  · rcases Finset.mem_filter.mp hF with ⟨hFm, rfl, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨mem_weakLHFinset.mpr (isWeakLatinHypercube_weakLHGraph hd (mem_weakLHFuncFinset.mp hFm)),
        weakLHGraph_def hd F ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m),
        weakLHGraph_def hd F ▸ Finset.mem_image_of_mem _ (Finset.mem_univ n)⟩
  · rcases Finset.mem_filter.mp hH with ⟨hHm, hp, hq⟩
    let F := (weakLHEquivFun hd).symm ⟨H, mem_weakLHFinset.mp hHm⟩
    exact ⟨F.1, Finset.mem_filter.mpr ⟨mem_weakLHFuncFinset.mpr F.2,
      (weakLHEquivFun_symm_apply hd ⟨H, mem_weakLHFinset.mp hHm⟩ m p).mpr hp,
      (weakLHEquivFun_symm_apply hd ⟨H, mem_weakLHFinset.mp hHm⟩ n q).mpr hq⟩,
      congrArg Subtype.val ((weakLHEquivFun hd).right_inv ⟨H, mem_weakLHFinset.mp hHm⟩)⟩

/-- Coordinate-permutation two-point probability around a fixed functional weak Latin hypercube
`F₀` as `(τ, π)` runs uniformly over `(Fin (d - 1) → Perm (Fin M)) × Perm (Fin M)`. -/
noncomputable def permWeakLHPairProb {d M : ℕ} (F₀ : (Fin (d - 1) → Fin M) → Fin M)
    (m n : Fin (d - 1) → Fin M) (p q : Fin M) : ℝ := by
  classical exact
    ((Finset.univ.filter fun σ : (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M) ↦
        permWeakLHFun σ.1 σ.2 F₀ m = p ∧ permWeakLHFun σ.1 σ.2 F₀ n = q).card : ℝ) /
      (Fintype.card ((Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)) : ℝ)

theorem permWeakLHPairProb_def {d M : ℕ} (F₀ : (Fin (d - 1) → Fin M) → Fin M)
    (m n : Fin (d - 1) → Fin M) (p q : Fin M) :
    permWeakLHPairProb F₀ m n p q =
      ((Finset.univ.filter fun σ : (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M) ↦
          permWeakLHFun σ.1 σ.2 F₀ m = p ∧ permWeakLHFun σ.1 σ.2 F₀ n = q).card : ℝ) /
        (Fintype.card ((Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)) : ℝ) := by
  classical unfold permWeakLHPairProb; convert rfl

private lemma card_subslice_weakLHFun {d M : ℕ}
    {F : (Fin (d - 1) → Fin M) → Fin M} (hF : IsWeakLatinHypercubeFun F)
    (m : Fin (d - 1) → Fin M) (q : Fin M) (T : Finset (Fin (d - 1))) :
    ((Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
        (∀ i ∉ T, n i = m i) ∧ F n = q).card : ℝ) =
      if T = ∅ then (if F m = q then 1 else 0) else (M : ℝ) ^ (T.card - 1) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [↓reduceIte]
    by_cases hFm : F m = q
    · have hsing : (Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
          (∀ i ∉ (∅ : Finset (Fin (d - 1))), n i = m i) ∧ F n = q) = {m} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, forall_true_left, Finset.mem_singleton]
        exact ⟨fun h ↦ funext h.1, fun h ↦ ⟨fun i ↦ congrFun h i, h ▸ hFm⟩⟩
      rw [hsing, Finset.card_singleton]; simp [hFm]
    · have hemp : (Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
          (∀ i ∉ (∅ : Finset (Fin (d - 1))), n i = m i) ∧ F n = q) = ∅ := by
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, forall_true_left, Finset.notMem_empty, iff_false, not_and]
        exact fun h ↦ funext h ▸ hFm
      rw [hemp, Finset.card_empty]; simp [hFm]
  · simp only [Finset.nonempty_iff_ne_empty.mp ⟨j₀, hj₀⟩, ↓reduceIte]
    let T' : Finset (Fin (d - 1)) := T.erase j₀
    let baseOf (v : T' → Fin M) (i : Fin (d - 1)) : Fin M := if hi : i ∈ T' then v ⟨i, hi⟩ else m i
    let choiceOf (v : T' → Fin M) : Fin M := ((hF (baseOf v) j₀).2 q).choose
    let mapFn (v : T' → Fin M) : Fin (d - 1) → Fin M := Function.update (baseOf v) j₀ (choiceOf v)
    have hcard : (Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
        (∀ i ∉ T, n i = m i) ∧ F n = q).card = Fintype.card (T' → Fin M) := by
      rw [← Finset.card_univ]
      refine (Finset.card_bij (fun v _ ↦ mapFn v) (fun v _ ↦ ?_)
        (fun _ _ _ _ hEq ↦ funext fun ⟨i, hi⟩ ↦ by
          simpa [mapFn, baseOf, Finset.ne_of_mem_erase hi, hi] using congrFun hEq i)
        (fun n hn ↦ ?_)).symm
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i hiT ↦ ?_,
          ((hF (baseOf v) j₀).2 q).choose_spec⟩⟩
        have hij : i ≠ j₀ := fun h ↦ hiT (h ▸ hj₀)
        have hiT' : i ∉ T' := fun h ↦ hiT (Finset.mem_of_mem_erase h)
        simp [mapFn, baseOf, hij, hiT']
      · rcases Finset.mem_filter.mp hn with ⟨_, hnm, hFn⟩
        let v : T' → Fin M := fun i ↦ n i.1
        have hupd : Function.update (baseOf v) j₀ (n j₀) = n := funext fun i ↦ by
          by_cases hij : i = j₀
          · subst hij; simp
          · by_cases hiT : i ∈ T
            · have hiT' : i ∈ T' := Finset.mem_erase.mpr ⟨hij, hiT⟩; simp [baseOf, hij, hiT', v]
            · have hiT' : i ∉ T' := fun h ↦ hiT (Finset.mem_of_mem_erase h)
              simp [baseOf, hij, hiT', hnm i hiT]
        have hcspec : F (Function.update (baseOf v) j₀ (choiceOf v)) = q :=
          ((hF (baseOf v) j₀).2 q).choose_spec
        have ht : choiceOf v = n j₀ :=
          (hF (baseOf v) j₀).1 (hcspec.trans (hFn.symm.trans (congrArg F hupd.symm)))
        exact ⟨v, Finset.mem_univ _, by dsimp only [mapFn]; rw [ht, hupd]⟩
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem hj₀, Nat.cast_pow]

/-- Exact deterministic inclusion-exclusion slice count for ANY functional weak $M$-Latin
hypercube `F`: given `m : Fin (d - 1) → Fin M`, `q : Fin M`, and `S : Finset (Fin (d - 1))`, the
number of points `n` differing from `m` in precisely the coordinates of `S` and satisfying
`F n = q` equals $(-1)^{|S|} [F(m) = q] + \frac{(M - 1)^{|S|} - (-1)^{|S|}}{M}$. -/
theorem card_exactDiffSlice_weakLHFun {d M : ℕ} (hM : 1 ≤ M)
    {F : (Fin (d - 1) → Fin M) → Fin M} (hF : IsWeakLatinHypercubeFun F)
    (m : Fin (d - 1) → Fin M) (q : Fin M) (S : Finset (Fin (d - 1))) :
    ((Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun i ↦ m i ≠ n i) = S ∧ F n = q).card : ℝ) =
      (-1 : ℝ) ^ S.card * (if F m = q then 1 else 0) +
        (((M : ℝ) - 1) ^ S.card - (-1 : ℝ) ^ S.card) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  let a (n : Fin (d - 1) → Fin M) : ℝ := if F n = q then 1 else 0
  have hcard_eq : ((Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun i ↦ m i ≠ n i) = S ∧ F n = q).card : ℝ) =
      ∑ n : Fin (d - 1) → Fin M,
        a n * (∏ i ∈ S, if m i ≠ n i then 1 else 0) * ∏ i ∈ Sᶜ, if m i = n i then 1 else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hS : (Finset.univ.filter fun i ↦ m i ≠ n i) = S
    · have hp1 : (∏ i ∈ S, if m i ≠ n i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [← hS] at hi; simp [(Finset.mem_filter.mp hi).2]
      have hp2 : (∏ i ∈ Sᶜ, if m i = n i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hnot : i ∉ Finset.univ.filter (fun j ↦ m j ≠ n j) := hS ▸ Finset.mem_compl.mp hi
          have hmi : m i = n i := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hmi]
      rw [hp1, hp2, mul_one, mul_one]; dsimp only [a]; split_ifs <;> simp_all
    · have hex : (∃ i ∈ S, m i = n i) ∨ (∃ i ∈ Sᶜ, m i ≠ n i) := by
        by_contra hnone; push Not at hnone
        exact hS (Finset.ext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hne; by_contra hiS; exact hne (hnone.2 i (Finset.mem_compl.mpr hiS))
          · intro hiS; exact hnone.1 i hiS)
      rcases hex with ⟨i₀, hi₀, heq⟩ | ⟨i₀, hi₀, hne⟩
      · have hp1 : (∏ i ∈ S, if m i ≠ n i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀ (by simp [heq])
        rw [hp1, mul_zero, zero_mul]; simp [hS]
      · have hp2 : (∏ i ∈ Sᶜ, if m i = n i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀ (by simp [hne])
        rw [hp2, mul_zero]; simp [hS]
  rw [hcard_eq]
  have hprod_expand (n : Fin (d - 1) → Fin M) :
      (∏ i ∈ S, if m i ≠ n i then (1 : ℝ) else 0) =
        ∑ W ∈ S.powerset, (-1 : ℝ) ^ W.card * ∏ i ∈ W, if m i = n i then 1 else 0 := by
    have h1 : (∏ i ∈ S, if m i ≠ n i then (1 : ℝ) else 0) =
        ∏ i ∈ S, ((if m i = n i then (-1 : ℝ) else 0) + 1) :=
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : m i = n i <;> simp [h]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hite (i : Fin (d - 1)) :
        (if m i = n i then (-1 : ℝ) else 0) = (-1 : ℝ) * (if m i = n i then 1 else 0) := by
      split_ifs <;> ring
    have hpw : (∏ i ∈ W, if m i = n i then (-1 : ℝ) else 0) =
        (-1 : ℝ) ^ W.card * ∏ i ∈ W, if m i = n i then 1 else 0 := by
      simp_rw [hite, Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_const_one, mul_one, hpw]
  simp_rw [hprod_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (W : Finset (Fin (d - 1))) (hW : W ∈ S.powerset) :
      (∑ n : Fin (d - 1) → Fin M,
        a n * ((-1 : ℝ) ^ W.card * ∏ i ∈ W, if m i = n i then 1 else 0) *
          ∏ i ∈ Sᶜ, if m i = n i then 1 else 0) =
      (-1 : ℝ) ^ W.card *
        if S \ W = ∅ then (if F m = q then 1 else 0) else (M : ℝ) ^ ((S \ W).card - 1) := by
    have hWS : W ⊆ S := Finset.mem_powerset.mp hW
    rw [← card_subslice_weakLHFun hF m q (S \ W)]
    have hfilt_card : ((Finset.univ.filter fun n : Fin (d - 1) → Fin M ↦
          (∀ i ∉ S \ W, n i = m i) ∧ F n = q).card : ℝ) =
        ∑ n : Fin (d - 1) → Fin M,
          a n * (∏ i ∈ W, if m i = n i then 1 else 0) * ∏ i ∈ Sᶜ, if m i = n i then 1 else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcond : (∀ i ∉ S \ W, n i = m i) ↔
          (∀ i ∈ W, m i = n i) ∧ (∀ i ∈ Sᶜ, m i = n i) := by
        constructor
        · intro h; exact ⟨fun i hi ↦ (h i fun hSW ↦ (Finset.mem_sdiff.mp hSW).2 hi).symm,
            fun i hi ↦ (h i fun hSW ↦ Finset.mem_compl.mp hi (Finset.mem_sdiff.mp hSW).1).symm⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases hiS : i ∈ S
          · exact (h1 i (by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩))).symm
          · exact (h2 i (Finset.mem_compl.mpr hiS)).symm
      by_cases hc : ∀ i ∉ S \ W, n i = m i
      · rcases hcond.mp hc with ⟨hc1, hc2⟩
        rw [Finset.prod_eq_one fun i hi ↦ by simp [hc1 i hi],
          Finset.prod_eq_one fun i hi ↦ by simp [hc2 i hi], mul_one, mul_one]
        have hif : (if (∀ i ∉ S \ W, n i = m i) ∧ F n = q then (1 : ℕ) else 0) =
            if F n = q then 1 else 0 :=
          if_congr ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩ rfl rfl
        rw [hif]; dsimp only [a]; split_ifs <;> simp
      · have hnot := mt hcond.mpr hc; push Not at hnot
        have hif : (if (∀ i ∉ S \ W, n i = m i) ∧ F n = q then (1 : ℕ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hc h.1).elim
        rw [hif, Nat.cast_zero]
        by_cases hc1 : ∀ i ∈ W, m i = n i
        · rcases hnot hc1 with ⟨i₀, hi₀, hne⟩
          rw [Finset.prod_eq_zero hi₀ (by simp [hne]), mul_zero]
        · push Not at hc1; rcases hc1 with ⟨i₀, hi₀, hne⟩
          rw [Finset.prod_eq_zero hi₀ (by simp [hne]), mul_zero, zero_mul]
    rw [hfilt_card, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [Finset.sum_congr rfl hterm]
  have hbij : (∑ W ∈ S.powerset, (-1 : ℝ) ^ W.card *
        if S \ W = ∅ then (if F m = q then 1 else 0) else (M : ℝ) ^ ((S \ W).card - 1)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        if T = ∅ then (if F m = q then 1 else 0) else (M : ℝ) ^ (T.card - 1) :=
    Finset.sum_bij (fun W _ ↦ S \ W)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun W₁ hW₁ W₂ hW₂ hEq ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW₁), hEq,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW₂)])
      (fun T hT ↦ ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
      (fun W hW ↦ by
        have hRS := Finset.mem_powerset.mp hW
        have hle := Finset.card_le_card hRS
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRS, Nat.sub_sub_self hle])
  rw [hbij, ← Finset.add_sum_erase S.powerset _ (Finset.empty_mem_powerset S)]
  simp only [↓reduceIte, Finset.card_empty, tsub_zero]
  congr 1
  have hmul : (M : ℝ) * ∑ T ∈ S.powerset.erase ∅,
      (-1 : ℝ) ^ (S.card - T.card) *
        (if T = ∅ then (if F m = q then 1 else 0) else (M : ℝ) ^ (T.card - 1)) =
      ∑ T ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (S.card - T.card) * (M : ℝ) ^ T.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hne : T ≠ ∅ := Finset.ne_of_mem_erase hT
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp only [hne, ↓reduceIte]
    calc (M : ℝ) * ((-1 : ℝ) ^ (S.card - T.card) * (M : ℝ) ^ (T.card - 1))
        = (-1 : ℝ) ^ (S.card - T.card) * ((M : ℝ) ^ (T.card - 1) * (M : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (S.card - T.card) * (M : ℝ) ^ T.card := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hfull : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (M : ℝ) ^ T.card =
      ((M : ℝ) - 1) ^ S.card := by
    rw [S.sum_powerset_apply_card (f := fun k ↦ (-1 : ℝ) ^ (S.card - k) * (M : ℝ) ^ k)]
    have hbin := Commute.add_pow (Commute.all (M : ℝ) (-1 : ℝ)) S.card
    rw [show (M : ℝ) + (-1 : ℝ) = (M : ℝ) - 1 by ring] at hbin
    rw [hbin]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have herase := Finset.add_sum_erase S.powerset
    (fun T ↦ (-1 : ℝ) ^ (S.card - T.card) * (M : ℝ) ^ T.card) (Finset.empty_mem_powerset S)
  simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one, hfull] at herase
  rw [eq_div_iff hM0, mul_comm, hmul]; linarith

private lemma card_perm_fixing_one_div {M : ℕ} (hM : 1 ≤ M) (x y : Fin M) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x = y).card : ℝ) /
      (Nat.factorial M : ℝ) = 1 / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hfnz : (Nat.factorial M : ℝ) ≠ 0 := by positivity
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin M))) =
      Finset.univ.biUnion (fun z : Fin M ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x = z) := by ext σ; simp
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun z : Fin M ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x = z) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have heq_card (z : Fin M) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x = z).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x = y).card :=
    Finset.card_bij (fun σ _ ↦ Equiv.swap y z * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Equiv.Perm.mul_def, (Finset.mem_filter.mp hσ).2]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap y z * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Equiv.Perm.mul_def, (Finset.mem_filter.mp hσ).2]⟩, by simp [← mul_assoc]⟩)
  have hsum := congrArg (fun u : Finset (Equiv.Perm (Fin M)) ↦ (u.card : ℝ)) hpart
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_biUnion hdisj,
    Nat.cast_sum] at hsum
  simp_rw [heq_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_eq_div_iff hfnz hM0]; linarith

private lemma card_perm_fixing_two_div {M : ℕ} (hM : 2 ≤ M) {x₁ x₂ y₁ y₂ : Fin M}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x₁ = y₁ ∧ σ x₂ = y₂).card : ℝ) /
      (Nat.factorial M : ℝ) = 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hM
  have hfnz : (Nat.factorial M : ℝ) ≠ 0 := by positivity
  let S (z : Fin M) : Finset (Equiv.Perm (Fin M)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x₁ = y₁ ∧ σ x₂ = z
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ x₁ = y₁) =
      (Finset.univ.erase y₁).biUnion S := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, S]
    exact ⟨fun h₁ ↦ ⟨σ x₂, ⟨fun h₂ ↦ hx (σ.injective (h₁.trans h₂.symm)), trivial⟩, h₁, rfl⟩,
      fun ⟨_, _, h₁, _⟩ ↦ h₁⟩
  have hdisj : ((Finset.univ.erase y₁ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint S :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
  have heq_card (z : Fin M) (hz : z ∈ Finset.univ.erase y₁) : (S z).card = (S y₂).card := by
    have hzy₁ : z ≠ y₁ := Finset.ne_of_mem_erase hz
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap y₂ z * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩
        exact ⟨by simp [Equiv.Perm.mul_def, h1, Equiv.swap_apply_of_ne_of_ne hy hzy₁.symm],
          by simp [Equiv.Perm.mul_def, h2]⟩⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap y₂ z * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩
        exact ⟨by simp [Equiv.Perm.mul_def, h1, Equiv.swap_apply_of_ne_of_ne hy hzy₁.symm],
          by simp [Equiv.Perm.mul_def, h2]⟩⟩, by simp [← mul_assoc]⟩)
  have hsum := congrArg
    (fun u : Finset (Equiv.Perm (Fin M)) ↦ (u.card : ℝ) / (Nat.factorial M : ℝ)) hpart
  rw [card_perm_fixing_one_div hM1 x₁ y₁, Finset.card_biUnion hdisj, Nat.cast_sum] at hsum
  have hsum_const : ∑ z ∈ Finset.univ.erase y₁, ((S z).card : ℝ) =
      ((M : ℝ) - 1) * ((S y₂).card : ℝ) := by
    calc ∑ z ∈ Finset.univ.erase y₁, ((S z).card : ℝ)
        = ∑ _z ∈ Finset.univ.erase y₁, ((S y₂).card : ℝ) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [heq_card z hz]
      _ = ((M : ℝ) - 1) * ((S y₂).card : ℝ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ y₁), Nat.cast_sub hM1]
  rw [hsum_const] at hsum
  change ((S y₂).card : ℝ) / (Nat.factorial M : ℝ) = _
  field_simp [hM0, hM1_ne, hfnz] at hsum ⊢
  linarith

private lemma card_tuple_perm_mapping_pair {k M : ℕ} (hM : 2 ≤ M)
    (m n m' n' : Fin k → Fin M)
    (hdiff : (Finset.univ.filter fun i ↦ m' i ≠ n' i) =
      (Finset.univ.filter fun i ↦ m i ≠ n i)) :
    ((Finset.univ.filter fun τ : Fin k → Equiv.Perm (Fin M) ↦
        (fun i ↦ (τ i).symm (m i)) = m' ∧ (fun i ↦ (τ i).symm (n i)) = n').card : ℝ) /
      (Fintype.card (Fin k → Equiv.Perm (Fin M)) : ℝ) =
    1 / ((M : ℝ) ^ k * ((M : ℝ) - 1) ^ hammingDist m n) := by
  have hM1 : 1 ≤ M := by omega
  let C (i : Fin k) : Finset (Equiv.Perm (Fin M)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ σ (m' i) = m i ∧ σ (n' i) = n i
  have hfilter_eq : (Finset.univ.filter fun τ : Fin k → Equiv.Perm (Fin M) ↦
      (fun i ↦ (τ i).symm (m i)) = m' ∧ (fun i ↦ (τ i).symm (n i)) = n') =
      Fintype.piFinset C := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, C,
      funext_iff, Equiv.symm_apply_eq]
    exact ⟨fun h i ↦ ⟨(h.1 i).symm, (h.2 i).symm⟩,
      fun h ↦ ⟨fun i ↦ (h i).1.symm, fun i ↦ (h i).2.symm⟩⟩
  rw [hfilter_eq, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_prod, Nat.cast_pow,
    show (∏ i : Fin k, ((C i).card : ℝ)) / (Nat.factorial M : ℝ) ^ k =
      ∏ i : Fin k, (((C i).card : ℝ) / (Nat.factorial M : ℝ)) by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  have hcoord (i : Fin k) :
      ((C i).card : ℝ) / (Nat.factorial M : ℝ) =
        if m i ≠ n i then 1 / ((M : ℝ) * ((M : ℝ) - 1)) else 1 / (M : ℝ) := by
    by_cases hmi : m i ≠ n i
    · have hm'i : m' i ≠ n' i := by
        have hmem : i ∈ Finset.univ.filter (fun j ↦ m j ≠ n j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
        rw [← hdiff] at hmem; exact (Finset.mem_filter.mp hmem).2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmi).elim]
      exact card_perm_fixing_two_div hM hm'i hmi
    · push Not at hmi
      have hm'i : m' i = n' i := by
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j ↦ m' j ≠ n' j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hdiff] at hmem; exact (Finset.mem_filter.mp hmem).2 hmi
      simp only [hmi, ne_eq, not_true_eq_false, ↓reduceIte]
      have hCi : C i = Finset.univ.filter (fun σ : Equiv.Perm (Fin M) ↦ σ (m' i) = m i) := by
        ext σ; simp [C, hmi, hm'i]
      rw [hCi, card_perm_fixing_one_div hM1 (m' i) (m i)]
  simp_rw [hcoord]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hM
  have hsplit : (∏ i : Fin k,
      if m i ≠ n i then 1 / ((M : ℝ) * ((M : ℝ) - 1)) else 1 / (M : ℝ)) =
      (∏ _i : Fin k, (1 / (M : ℝ))) *
        ∏ i : Fin k, (if m i ≠ n i then 1 / ((M : ℝ) - 1) else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · field_simp [hM0, hM1_ne]
    · ring
  rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_filter,
    Finset.prod_const]
  change (1 / (M : ℝ)) ^ k * (1 / ((M : ℝ) - 1)) ^ hammingDist m n = _
  rw [one_div_pow, one_div_pow, one_div_mul_one_div]

private lemma card_output_perm_mapping_pair {M : ℕ} (hM : 2 ≤ M) (a b p q : Fin M) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ π a = p ∧ π b = q).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) =
    if p = q then (if a = b then 1 / (M : ℝ) else 0)
    else (if a = b then 0 else 1 / ((M : ℝ) * ((M : ℝ) - 1))) := by
  have hM1 : 1 ≤ M := by omega
  rw [Fintype.card_perm, Fintype.card_fin]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      rw [show (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ π a = p ∧ π a = p) =
          Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ π a = p by ext π; simp,
        card_perm_fixing_one_div hM1 a p]
    · simp only [hab, ↓reduceIte]
      have hemp : (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ π a = p ∧ π b = p) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; exact fun h1 h2 ↦ hab (π.injective (h1.trans h2.symm))
      simp [hemp]
  · simp only [hpq, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      have hemp : (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ π a = p ∧ π a = q) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; exact fun h1 h2 ↦ hpq (h1.symm.trans h2)
      simp [hemp]
    · simp only [hab, ↓reduceIte]; exact card_perm_fixing_two_div hM hab hpq

/-- For ANY fixed functional weak $M$-Latin hypercube `F₀` ($M \ge 2$), the two-point value
distribution `permWeakLHPairProb F₀ m n p q` under uniform coordinate permutations equals
`hammingPairProb M (hammingDist m n) p q`. -/
theorem permWeakLHPairProb_eq_hammingPairProb {d M : ℕ} (hM : 2 ≤ M)
    {F₀ : (Fin (d - 1) → Fin M) → Fin M} (hF₀ : IsWeakLatinHypercubeFun F₀)
    (m n : Fin (d - 1) → Fin M) (p q : Fin M) :
    permWeakLHPairProb F₀ m n p q = hammingPairProb M (hammingDist m n) p q := by
  classical
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hM
  let S : Finset (Fin (d - 1)) := Finset.univ.filter fun i ↦ m i ≠ n i
  have hS_card : S.card = hammingDist m n := rfl
  rw [permWeakLHPairProb_def, Fintype.card_prod, Nat.cast_mul]
  have hcard : (Finset.univ.filter fun σ :
        (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M) ↦
        permWeakLHFun σ.1 σ.2 F₀ m = p ∧ permWeakLHFun σ.1 σ.2 F₀ n = q).card =
      ∑ τ : Fin (d - 1) → Equiv.Perm (Fin M),
        (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦
          π (F₀ fun i ↦ (τ i).symm (m i)) = p ∧ π (F₀ fun i ↦ (τ i).symm (n i)) = q).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [hcard, Nat.cast_sum, mul_comm (Fintype.card (Fin (d - 1) → Equiv.Perm (Fin M)) : ℝ),
    ← div_div, Finset.sum_div, Finset.sum_div]
  let D : Finset ((Fin (d - 1) → Fin M) × (Fin (d - 1) → Fin M)) :=
    Finset.univ.filter fun mn' ↦ (Finset.univ.filter fun i ↦ mn'.1 i ≠ mn'.2 i) = S
  let outProb (a b : Fin M) : ℝ :=
    if p = q then (if a = b then 1 / (M : ℝ) else 0)
    else (if a = b then 0 else 1 / ((M : ℝ) * ((M : ℝ) - 1)))
  simp_rw [card_output_perm_mapping_pair hM]
  change (∑ τ : Fin (d - 1) → Equiv.Perm (Fin M),
      outProb (F₀ fun i ↦ (τ i).symm (m i)) (F₀ fun i ↦ (τ i).symm (n i)) /
        (Fintype.card (Fin (d - 1) → Equiv.Perm (Fin M)) : ℝ)) = _
  have hpart : (Finset.univ : Finset (Fin (d - 1) → Equiv.Perm (Fin M))) =
      D.biUnion (fun mn' ↦ Finset.univ.filter fun τ : Fin (d - 1) → Equiv.Perm (Fin M) ↦
        (fun i ↦ (τ i).symm (m i)) = mn'.1 ∧ (fun i ↦ (τ i).symm (n i)) = mn'.2) := by
    ext τ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, D]
    exact ⟨(fun i ↦ (τ i).symm (m i), fun i ↦ (τ i).symm (n i)), by ext i; simp [S], rfl, rfl⟩
  have hdisj : (D : Set ((Fin (d - 1) → Fin M) × (Fin (d - 1) → Fin M))).PairwiseDisjoint
      (fun mn' ↦ Finset.univ.filter fun τ : Fin (d - 1) → Equiv.Perm (Fin M) ↦
        (fun i ↦ (τ i).symm (m i)) = mn'.1 ∧ (fun i ↦ (τ i).symm (n i)) = mn'.2) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Prod.ext ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
        ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))
  have hgroup : (∑ τ : Fin (d - 1) → Equiv.Perm (Fin M),
        outProb (F₀ fun i ↦ (τ i).symm (m i)) (F₀ fun i ↦ (τ i).symm (n i)) /
          (Fintype.card (Fin (d - 1) → Equiv.Perm (Fin M)) : ℝ)) =
      ∑ mn' ∈ D, outProb (F₀ mn'.1) (F₀ mn'.2) *
          (1 / ((M : ℝ) ^ (d - 1) * ((M : ℝ) - 1) ^ hammingDist m n)) := by
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun mn' hmn' ↦ ?_
    rw [← card_tuple_perm_mapping_pair hM m n mn'.1 mn'.2 (Finset.mem_filter.mp hmn').2]
    calc _ = ∑ _τ ∈ Finset.univ.filter (fun τ : Fin (d - 1) → Equiv.Perm (Fin M) ↦
            (fun i ↦ (τ i).symm (m i)) = mn'.1 ∧ (fun i ↦ (τ i).symm (n i)) = mn'.2),
          outProb (F₀ mn'.1) (F₀ mn'.2) /
            (Fintype.card (Fin (d - 1) → Equiv.Perm (Fin M)) : ℝ) :=
            Finset.sum_congr rfl fun τ hτ ↦ by
              rcases (Finset.mem_filter.mp hτ).2 with ⟨h1, h2⟩; rw [h1, h2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_left_comm]
  rw [hgroup, ← Finset.sum_mul]
  have hD_sum : ∑ mn' ∈ D, outProb (F₀ mn'.1) (F₀ mn'.2) =
      ∑ m' : Fin (d - 1) → Fin M,
        ∑ n' ∈ Finset.univ.filter (fun n' : Fin (d - 1) → Fin M ↦
          (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S), outProb (F₀ m') (F₀ n') := by
    have hD_eq : D = Finset.univ.biUnion (fun m' : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
          (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S).image (fun n' ↦ (m', n'))) := by
      ext ⟨m', n'⟩; simp [D]
    have hD_disj :
        ((Finset.univ : Finset (Fin (d - 1) → Fin M)) : Set (Fin (d - 1) → Fin M)).PairwiseDisjoint
          (fun m' : Fin (d - 1) → Fin M ↦
            (Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
              (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S).image (fun n' ↦ (m', n'))) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hD_eq, Finset.sum_biUnion hD_disj]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  rw [hD_sum, hammingPairProb_eq_natPow hM]
  have hinner_eq (m' : Fin (d - 1) → Fin M) :
      ((Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
          (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S ∧ F₀ n' = F₀ m').card : ℝ) =
        (-1 : ℝ) ^ hammingDist m n +
          (((M : ℝ) - 1) ^ hammingDist m n - (-1 : ℝ) ^ hammingDist m n) / (M : ℝ) := by
    simpa [hS_card] using card_exactDiffSlice_weakLHFun hM1 hF₀ m' (F₀ m') S
  have htotal_slice (m' : Fin (d - 1) → Fin M) :
      ((Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
          (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S).card : ℝ) =
        ((M : ℝ) - 1) ^ hammingDist m n := by
    let F : Fin (d - 1) → Finset (Fin M) :=
      fun i ↦ if i ∈ S then Finset.univ.erase (m' i) else {m' i}
    have hpi : (Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S) = Fintype.piFinset F := by
      ext n'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.ext_iff, F]
      exact ⟨fun hS i ↦ by
          by_cases hi : i ∈ S
          · simp [hi, Ne.symm ((hS i).mpr hi)]
          · simp only [hi, ↓reduceIte, Finset.mem_singleton]
            by_contra hne; exact hi ((hS i).mp (Ne.symm hne)),
        fun hF i ↦ by
          have hi := hF i
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte, Finset.mem_erase] at hi
            exact ⟨fun _ ↦ hiS, fun _ ↦ Ne.symm hi.1⟩
          · simp only [hiS, ↓reduceIte, Finset.mem_singleton] at hi
            exact ⟨fun hne ↦ (hne hi.symm).elim, fun h ↦ (hiS h).elim⟩⟩
    rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
    have hfc (i : Fin (d - 1)) : ((F i).card : ℝ) = if i ∈ S then (M : ℝ) - 1 else 1 := by
      dsimp only [F]; split_ifs
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hM1, Nat.cast_one]
      · simp
    simp_rw [hfc, ← Finset.prod_filter, Finset.prod_const]
    rw [show (Finset.univ.filter fun i : Fin (d - 1) ↦ i ∈ S) = S by ext i; simp, hS_card]
  have hMd : (M : ℝ) ^ (d - 1) ≠ 0 := by positivity
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]
    have hm'_val (m' : Fin (d - 1) → Fin M) :
        ∑ n' ∈ Finset.univ.filter (fun n' : Fin (d - 1) → Fin M ↦
            (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S), outProb (F₀ m') (F₀ n') =
          ((-1 : ℝ) ^ hammingDist m n +
            (((M : ℝ) - 1) ^ hammingDist m n - (-1 : ℝ) ^ hammingDist m n) / (M : ℝ)) *
            (1 / (M : ℝ)) := by
      simp only [outProb, hpq, ↓reduceIte, ← Finset.sum_filter]
      rw [show ((Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
            (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S).filter fun n' ↦ F₀ m' = F₀ n') =
          Finset.univ.filter fun n' : Fin (d - 1) → Fin M ↦
            (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S ∧ F₀ n' = F₀ m' by ext n'; simp [eq_comm],
        Finset.sum_const, nsmul_eq_mul, hinner_eq m']
    simp_rw [hm'_val, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hM0, hM1_ne, hMd]; ring
  · simp only [hpq, ↓reduceIte]
    have hm'_val (m' : Fin (d - 1) → Fin M) :
        ∑ n' ∈ Finset.univ.filter (fun n' : Fin (d - 1) → Fin M ↦
            (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S), outProb (F₀ m') (F₀ n') =
          (((M : ℝ) - 1) ^ hammingDist m n -
            ((-1 : ℝ) ^ hammingDist m n +
              (((M : ℝ) - 1) ^ hammingDist m n - (-1 : ℝ) ^ hammingDist m n) / (M : ℝ))) *
            (1 / ((M : ℝ) * ((M : ℝ) - 1))) := by
      simp only [outProb, hpq, ↓reduceIte]
      let U := Finset.univ.filter (fun n' : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S)
      let Ueq := Finset.univ.filter (fun n' : Fin (d - 1) → Fin M ↦
        (Finset.univ.filter fun i ↦ m' i ≠ n' i) = S ∧ F₀ n' = F₀ m')
      have hsub : Ueq ⊆ U := fun _ hn' ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn').2.1⟩
      have h1 : ∑ n' ∈ U, (if F₀ m' = F₀ n' then (0 : ℝ) else 1 / ((M : ℝ) * ((M : ℝ) - 1))) =
          ∑ _n' ∈ U \ Ueq, (1 / ((M : ℝ) * ((M : ℝ) - 1))) := by
        have hrew : ∑ n' ∈ U,
              (if F₀ m' = F₀ n' then (0 : ℝ) else 1 / ((M : ℝ) * ((M : ℝ) - 1))) =
            ∑ n' ∈ U, (if ¬ F₀ m' = F₀ n' then 1 / ((M : ℝ) * ((M : ℝ) - 1)) else 0) :=
          Finset.sum_congr rfl fun n' _ ↦ by by_cases h : F₀ m' = F₀ n' <;> simp [h]
        rw [hrew, ← Finset.sum_filter]; congr 1; ext n'
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, U, Ueq,
          not_and, eq_comm]
        exact ⟨fun ⟨hS, hne⟩ ↦ ⟨hS, fun _ ↦ hne⟩, fun ⟨hS, h⟩ ↦ ⟨hS, h hS⟩⟩
      change ∑ n' ∈ U, _ = _
      rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.cast_sub (Finset.card_le_card hsub), htotal_slice m', hinner_eq m']
    simp_rw [hm'_val, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hM0, hM1_ne, hMd]; ring

/-- Summing any function over `weakLHFuncFinset d M` is invariant under `permWeakLHFun τ π`. -/
theorem sum_weakLHFuncFinset_permWeakLHFun {d M : ℕ}
    (τ : Fin (d - 1) → Equiv.Perm (Fin M)) (π : Equiv.Perm (Fin M))
    {α : Type*} [AddCommMonoid α] (f : ((Fin (d - 1) → Fin M) → Fin M) → α) :
    ∑ F ∈ weakLHFuncFinset d M, f (permWeakLHFun τ π F) = ∑ F ∈ weakLHFuncFinset d M, f F := by
  have hinv_left (F : (Fin (d - 1) → Fin M) → Fin M) :
      permWeakLHFun τ⁻¹ π⁻¹ (permWeakLHFun τ π F) = F := funext fun u ↦ by
    simp only [permWeakLHFun_apply, Pi.inv_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
    exact (π.symm_apply_apply _).trans (congrArg F (funext fun i ↦ (τ i).symm_apply_apply (u i)))
  have hinv_right (F : (Fin (d - 1) → Fin M) → Fin M) :
      permWeakLHFun τ π (permWeakLHFun τ⁻¹ π⁻¹ F) = F := funext fun u ↦ by
    simp only [permWeakLHFun_apply, Pi.inv_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
    exact (π.apply_symm_apply _).trans (congrArg F (funext fun i ↦ (τ i).apply_symm_apply (u i)))
  refine Finset.sum_bij (fun F _ ↦ permWeakLHFun τ π F)
    (fun F hF ↦ mem_weakLHFuncFinset.mpr
      (isWeakLatinHypercubeFun_permWeakLHFun τ π (mem_weakLHFuncFinset.mp hF)))
    (fun _ _ _ _ hEq ↦ by
      have h := congrArg (permWeakLHFun τ⁻¹ π⁻¹) hEq; rwa [hinv_left, hinv_left] at h)
    (fun F hF ↦ ⟨permWeakLHFun τ⁻¹ π⁻¹ F,
      mem_weakLHFuncFinset.mpr
        (isWeakLatinHypercubeFun_permWeakLHFun τ⁻¹ π⁻¹ (mem_weakLHFuncFinset.mp hF)),
      hinv_right F⟩)
    (fun _ _ ↦ rfl)

/-- For $M \ge 2$, the uniform two-point value probability `weakLHPairProb m n p q` over all
weak $M$-Latin hypercubes equals `hammingPairProb M (hammingDist m n) p q`. -/
theorem weakLHPairProb_eq_hammingPairProb {d M : ℕ} (hM : 2 ≤ M)
    (m n : Fin (d - 1) → Fin M) (p q : Fin M) :
    weakLHPairProb m n p q = hammingPairProb M (hammingDist m n) p q := by
  classical
  have hcard_pos : (0 : ℝ) < ((weakLHFuncFinset d M).card : ℝ) := by
    exact_mod_cast card_weakLHFuncFinset_pos (d := d) (by omega)
  have hperm_pos :
      (0 : ℝ) < (Fintype.card ((Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let ind (F : (Fin (d - 1) → Fin M) → Fin M) : ℝ := if F m = p ∧ F n = q then 1 else 0
  have hcard_sum : (((weakLHFuncFinset d M).filter fun F ↦ F m = p ∧ F n = q).card : ℝ) =
      ∑ F ∈ weakLHFuncFinset d M, ind F := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun F _ ↦ by dsimp only [ind]; split_ifs <;> simp
  rw [weakLHPairProb_def, hcard_sum]
  have havg : (∑ F ∈ weakLHFuncFinset d M, ind F) =
      (∑ σ : (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M),
        ∑ F ∈ weakLHFuncFinset d M, ind (permWeakLHFun σ.1 σ.2 F)) /
        (Fintype.card ((Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)) : ℝ) := by
    simp_rw [sum_weakLHFuncFinset_permWeakLHFun]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hperm_pos.ne']
  rw [havg, Finset.sum_comm, Finset.sum_div]
  have hF_inner (F : (Fin (d - 1) → Fin M) → Fin M) (hF : F ∈ weakLHFuncFinset d M) :
      (∑ σ : (Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M),
          ind (permWeakLHFun σ.1 σ.2 F)) /
        (Fintype.card ((Fin (d - 1) → Equiv.Perm (Fin M)) × Equiv.Perm (Fin M)) : ℝ) =
      hammingPairProb M (hammingDist m n) p q := by
    rw [← permWeakLHPairProb_eq_hammingPairProb hM (mem_weakLHFuncFinset.mp hF) m n p q,
      permWeakLHPairProb_def, Finset.card_filter, Nat.cast_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [ind]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hF_inner, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard_pos.ne']

end Papers.arxiv_2502_20828
