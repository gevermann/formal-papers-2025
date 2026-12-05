module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.BarnesWallMinimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Maximal-Rank Product States: Existence, Openness, and Density

This module formalizes Section 6 (`main.tex:787-870`) and Theorem `thm_product_state_dense` from
Section 1 (`main.tex:259-261`):
- `IsProductState` and `ProductStateSet`: normalized `n`-qubit product states in `Qubits n`.
- `VkSpaces`, `WkSpaces`, and `minWkSpace`: subspaces spanned by `k` linearly independent stabilizer
  states and their nonempty intersections (`main.tex:790-792`), together with finiteness.
- `obs_Wk_eq_iInf` and `obs_minWkSpace`: Observations `main.tex:793-797` and `807-813`.
- `lem_ball_subset_minWkSpace` and `lem_subspace_eq_top_of_contains_open_product`: Lemmas
  `main.tex:830-832` and `836-838`.
- `thm_product_state_exist`: existence of an `n`-qubit product state with exact stabilizer rank
  `2^n` (`main.tex:820-822`).
- `thm_product_state_dense`: product states of stabilizer rank `2^n` form an open and dense subset
  of the set of product states (`main.tex:259-261, 856-858`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset Metric

private theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← e.sum_comp, Fintype.sum_bool, add_comm]
  rfl

/-! ### Product States (`main.tex:787-789`) -/

/-- Tensor product `⨂_{i : Fin n} f i` of `n` single-qubit states. -/
noncomputable def prodTensor {n : ℕ} (f : Fin n → Qubits 1) : Qubits n :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin n, (f i).ofLp (fun _ ↦ x i)

@[simp]
theorem prodTensor_apply {n : ℕ} (f : Fin n → Qubits 1) (x : Fin n → Bool) :
    (prodTensor f).ofLp x = ∏ i : Fin n, (f i).ofLp (fun _ ↦ x i) := by
  rfl

theorem norm_prodTensor {n : ℕ} (f : Fin n → Qubits 1) :
    ‖prodTensor f‖ = ∏ i : Fin n, ‖f i‖ := by
  have hsq : ‖prodTensor f‖ ^ 2 = (∏ i : Fin n, ‖f i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    have hterm (x : Fin n → Bool) :
        ‖(prodTensor f).ofLp x‖ ^ 2 = ∏ i : Fin n, ‖(f i).ofLp (fun _ ↦ x i)‖ ^ 2 := by
      rw [prodTensor_apply, norm_prod, Finset.prod_pow]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
    rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ ‖(f i).ofLp (fun _ ↦ b)‖ ^ 2).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp [add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp hsq

/-- A pure `n`-qubit state is a product state if it is a tensor product of `n` unit single-qubit
states (`main.tex:787-822`). -/
def IsProductState {n : ℕ} (ψ : Qubits n) : Prop :=
  ∃ f : Fin n → Qubits 1, (∀ i, ‖f i‖ = 1) ∧ ψ = prodTensor f

/-- The set of `n`-qubit product states equipped with the subspace topology from `Qubits n`. -/
def ProductStateSet (n : ℕ) : Set (Qubits n) :=
  { ψ | IsProductState ψ }

theorem IsProductState.norm_eq_one {n : ℕ} {ψ : Qubits n} (hψ : IsProductState ψ) :
    ‖ψ‖ = 1 := by
  rcases hψ with ⟨f, hf, rfl⟩
  rw [norm_prodTensor]
  exact Finset.prod_eq_one fun i _ ↦ hf i

theorem ketZero_eq_prodTensor (n : ℕ) : ketZero n = prodTensor (fun _ ↦ ketZero 1) := by
  ext x
  rw [prodTensor_apply, ketZero_eq_ket n, ket_apply]
  by_cases hx : x = fun _ ↦ false
  · subst hx; simp [ketZero_eq_ket, ket_apply]
  · rw [ite_eq_right hx]
    have hex : ∃ i : Fin n, x i = true := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
    rcases hex with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : (fun _ : Fin 1 ↦ x i) ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h 0; simp [hi] at this
    simp [ketZero_eq_ket, ket_apply, hne]

theorem ketZero_mem_productStateSet (n : ℕ) : ketZero n ∈ ProductStateSet n :=
  ⟨fun _ ↦ ketZero 1, fun _ ↦ norm_ketZero 1, ketZero_eq_prodTensor n⟩

/-! ### The `V_k` and `W_k` Subspace Families (`main.tex:790-818`) -/

/-- The family `\mathcal V_k` of subspaces of `ℂ^{2^n}` spanned by `k` linearly independent
stabilizer states (`main.tex:790-792`). -/
def VkSpaces (n k : ℕ) : Set (Submodule ℂ (Qubits n)) :=
  { A | ∃ s : Fin k → Qubits n,
      (∀ i, IsStabilizerState (s i)) ∧ LinearIndependent ℂ s ∧ A = Submodule.span ℂ (Set.range s) }

/-- The family `\mathcal W_k` of subspaces of `ℂ^{2^n}` formed as nonempty intersections of `V_k`
subspaces (`main.tex:790-792`). -/
def WkSpaces (n k : ℕ) : Set (Submodule ℂ (Qubits n)) :=
  { B | ∃ S : Set (Submodule ℂ (Qubits n)),
      S.Nonempty ∧ S ⊆ VkSpaces n k ∧ B = ⨅ A ∈ S, A }

/-- The minimal `W_k` subspace `\mathcal W_{k, v}` containing `v` (`main.tex:807-813`). -/
def minWkSpace (n k : ℕ) (v : Qubits n) : Submodule ℂ (Qubits n) :=
  ⨅ A ∈ { A ∈ VkSpaces n k | v ∈ A }, A

theorem VkSpaces_finite (n k : ℕ) : (VkSpaces n k).Finite := by
  let U : Set (Qubits n) := { v | v ∈ barnesWallLattice n ∧ ‖v‖ = 1 }
  have hU_fin : U.Finite := (finite_barnesWallLattice_norm_le n 1).subset fun v hv ↦ ⟨hv.1, hv.2.le⟩
  let f : (Fin k → U) → Submodule ℂ (Qubits n) :=
    fun t ↦ Submodule.span ℂ (Set.range fun i ↦ (t i : Qubits n))
  have : Finite U := hU_fin.to_subtype
  refine (Set.finite_range f).subset ?_
  rintro A ⟨s, hs, -, rfl⟩
  have hphase : ∀ i : Fin k, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • s i ∈ barnesWallLattice n :=
    fun i ↦ isStabilizerState_mem_barnesWallLattice_upToPhase (hs i)
  choose ω hω hω_bw using hphase
  let t : Fin k → U := fun i ↦
    ⟨ω i • s i, hω_bw i, by rw [norm_smul, hω i, (hs i).norm_eq_one, mul_one]⟩
  refine ⟨t, ?_⟩
  dsimp only [f]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ (ω i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hω0 : ω i ≠ 0 := norm_ne_zero_iff.mp (by rw [hω i]; norm_num)
    have hmem : (ω i)⁻¹ • (ω i • s i) ∈ Submodule.span ℂ (Set.range fun j ↦ (t j : Qubits n)) :=
      Submodule.smul_mem _ (ω i)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [inv_smul_smul₀ hω0] at hmem

theorem WkSpaces_finite (n k : ℕ) : (WkSpaces n k).Finite := by
  have hfin : (Set.powerset (VkSpaces n k)).Finite := (VkSpaces_finite n k).powerset
  refine (hfin.image fun S ↦ ⨅ A ∈ S, A).subset ?_
  rintro B ⟨S, -, hSsub, rfl⟩
  exact ⟨S, hSsub, rfl⟩

theorem finrank_le_of_mem_VkSpaces {n k : ℕ} {A : Submodule ℂ (Qubits n)}
    (hA : A ∈ VkSpaces n k) : Module.finrank ℂ A ≤ k := by
  rcases hA with ⟨s, -, hli, rfl⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_le_of_mem_WkSpaces {n k : ℕ} {B : Submodule ℂ (Qubits n)}
    (hB : B ∈ WkSpaces n k) : Module.finrank ℂ B ≤ k := by
  rcases hB with ⟨S, ⟨A, hAS⟩, hSsub, rfl⟩
  have hle : (⨅ C ∈ S, C) ≤ A := iInf₂_le A hAS
  exact (Submodule.finrank_mono hle).trans (finrank_le_of_mem_VkSpaces (hSsub hAS))

/-- Observation (`main.tex:793-797`): every `W_k` subspace `B` equals the intersection of all `V_k`
subspaces containing `B`. -/
theorem obs_Wk_eq_iInf {n k : ℕ} {B : Submodule ℂ (Qubits n)} (hB : B ∈ WkSpaces n k) :
    B = ⨅ A ∈ { A ∈ VkSpaces n k | B ≤ A }, A := by
  rcases hB with ⟨S, -, hSsub, rfl⟩
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun A hA ↦ hA.2
  · exact le_iInf₂ fun A hAS ↦ iInf₂_le A ⟨hSsub hAS, iInf₂_le A hAS⟩

/-- Observation (`main.tex:807-813`): whenever `v` belongs to some `V_k` subspace,
`\mathcal W_{k,v}` is the unique least `W_k` subspace containing `v`. -/
theorem obs_minWkSpace {n k : ℕ} {v : Qubits n} (hv : ∃ A ∈ VkSpaces n k, v ∈ A) :
    minWkSpace n k v ∈ WkSpaces n k ∧ v ∈ minWkSpace n k v ∧
      ∀ B ∈ WkSpaces n k, v ∈ B → minWkSpace n k v ≤ B := by
  refine ⟨⟨{ A ∈ VkSpaces n k | v ∈ A }, hv, fun A hA ↦ hA.1, rfl⟩, ?_, ?_⟩
  · rw [minWkSpace, Submodule.mem_iInf]
    intro A
    rw [Submodule.mem_iInf]
    intro hA
    exact hA.2
  · intro B hB hvB
    rw [obs_Wk_eq_iInf hB]
    exact le_iInf₂ fun A hA ↦ iInf₂_le A ⟨hA.1, hA.2 hvB⟩

private theorem extend_linearIndependent_stabilizer {n : ℕ} :
    ∀ {r k : ℕ} {s : Fin r → Qubits n}, r ≤ k → k ≤ 2 ^ n →
      (∀ i, IsStabilizerState (s i)) → LinearIndependent ℂ s →
      ∃ t : Fin k → Qubits n, (∀ i, IsStabilizerState (t i)) ∧ LinearIndependent ℂ t ∧
        Submodule.span ℂ (Set.range s) ≤ Submodule.span ℂ (Set.range t) := by
  intro r k
  induction hdiff : k - r generalizing r k with
  | zero =>
    intro s hrk _ hs hli
    have hreq : r = k := by omega
    subst hreq
    exact ⟨s, hs, hli, le_rfl⟩
  | succ d ih =>
    intro s hrk hk2 hs hli
    have hr_lt : r < 2 ^ n := by omega
    let V : Submodule ℂ (Qubits n) := Submodule.span ℂ (Set.range s)
    have hV_fin : Module.finrank ℂ V = r := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have htop_fin : Module.finrank ℂ (Qubits n) = 2 ^ n := by
      rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℂ V = Module.finrank ℂ (Qubits n) := by
        rw [htop]; exact finrank_top ℂ (Qubits n)
      omega
    have hex_ket : ∃ x : Fin n → Bool, ket x ∉ V := by
      by_contra h
      push Not at h
      apply hV_ne_top
      rw [eq_top_iff]
      intro v _
      rw [← sum_smul_ket v]
      exact Submodule.sum_mem V fun x _ ↦ Submodule.smul_mem V (v.ofLp x) (h x)
    rcases hex_ket with ⟨x, hx⟩
    let s' : Fin (r + 1) → Qubits n := Fin.snoc s (ket x)
    have hs'_st : ∀ i, IsStabilizerState (s' i) := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [s'] using isStabilizerState_ket x
      · simpa [s'] using hs j
    have hs'_li : LinearIndependent ℂ s' := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_castSucc] at ha
      simp only [s', Fin.snoc_castSucc, Fin.snoc_last] at ha
      have hlast : a (Fin.last r) = 0 := by
        by_contra hne
        have hmem : ket x ∈ V := by
          have heq : ket x = -(a (Fin.last r))⁻¹ • ∑ j : Fin r, a j.castSucc • s j := by
            have h1 : a (Fin.last r) • ket x = -∑ j : Fin r, a j.castSucc • s j :=
              eq_neg_of_add_eq_zero_right ha
            calc ket x = (a (Fin.last r))⁻¹ • (a (Fin.last r) • ket x) := by
                  rw [inv_smul_smul₀ hne]
              _ = (a (Fin.last r))⁻¹ • (-∑ j : Fin r, a j.castSucc • s j) := by rw [h1]
              _ = -(a (Fin.last r))⁻¹ • ∑ j : Fin r, a j.castSucc • s j := by
                  rw [smul_neg, neg_smul]
          rw [heq]
          exact Submodule.smul_mem V _ (Submodule.sum_mem V fun j _ ↦
            Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩))
        exact hx hmem
      rw [hlast, zero_smul, add_zero] at ha
      have hcast := Fintype.linearIndependent_iff.mp hli (fun j ↦ a j.castSucc) ha
      intro i
      exact Fin.lastCases hlast hcast i
    have hspan_le : V ≤ Submodule.span ℂ (Set.range s') := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, by simp [s']⟩
    obtain ⟨t, ht_st, ht_li, ht_le⟩ :=
      ih (r := r + 1) (k := k) (by omega) (by omega) hk2 hs'_st hs'_li
    exact ⟨t, ht_st, ht_li, hspan_le.trans ht_le⟩

theorem stabilizerRank_le_iff_exists_mem_VkSpaces {n k : ℕ} (hk : k ≤ 2 ^ n) (v : Qubits n) :
    stabilizerRank v ≤ k ↔ ∃ A ∈ VkSpaces n k, v ∈ A := by
  constructor
  · intro hle
    obtain ⟨s, c, hs, hli, hv⟩ := exists_linearIndependent_stabilizerDecomp v
    obtain ⟨t, ht_st, ht_li, ht_span⟩ := extend_linearIndependent_stabilizer hle hk hs hli
    refine ⟨Submodule.span ℂ (Set.range t), ⟨t, ht_st, ht_li, rfl⟩, ?_⟩
    apply ht_span
    let S : Submodule ℂ (Qubits n) := Submodule.span ℂ (Set.range s)
    change v ∈ S
    rw [hv]
    exact Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S (c j) (Submodule.subset_span ⟨j, rfl⟩)
  · rintro ⟨A, ⟨s, hs, -, rfl⟩, hvA⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hvA
    rcases hvA with ⟨c, hc⟩
    exact stabilizerRank_le_of_hasStabilizerDecomp
      ((hasStabilizerDecomp_iff _ _).mpr ⟨s, c, hs, hc.symm⟩)

/-! ### Key Topological Lemmas (`main.tex:830-846`) -/

/-- Lemma (`main.tex:830-832`): if `φ ∈ U` maximizes `\mathcal W_{k, φ}` on `U` and `B ⊆ U` avoids
every `A ∈ \mathcal V_k` not containing `φ`, then `B ⊆ \mathcal W_{k, φ}`. -/
theorem lem_ball_subset_minWkSpace {n k : ℕ} {U B : Set (Qubits n)} {φ : Qubits n}
    (hBU : B ⊆ U) (hU_cov : ∀ b ∈ U, ∃ A ∈ VkSpaces n k, b ∈ A)
    (hmax : ∀ b ∈ U, minWkSpace n k φ ≤ minWkSpace n k b → minWkSpace n k b = minWkSpace n k φ)
    (havoid : ∀ A ∈ VkSpaces n k, φ ∉ A → ∀ b ∈ B, b ∉ A) :
    B ⊆ (minWkSpace n k φ : Set (Qubits n)) := by
  intro b hb
  have hle : minWkSpace n k φ ≤ minWkSpace n k b := by
    refine le_iInf₂ fun A hA ↦ iInf₂_le A ⟨hA.1, ?_⟩
    by_contra hnot
    exact havoid A hA.1 hnot b hb hA.2
  have heq : minWkSpace n k b = minWkSpace n k φ := hmax b (hBU hb) hle
  rw [← heq]
  exact (obs_minWkSpace (hU_cov b (hBU hb))).2.1

private noncomputable def singleQubitUnitFromState (q : Qubits 1) (hq : ‖q‖ = 1) :
    Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  let a : ℂ := q.ofLp (fun _ ↦ false)
  let b : ℂ := q.ofLp (fun _ ↦ true)
  let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    Matrix.of fun y x ↦
      if x 0 then (if y 0 then star a else -star b)
      else (if y 0 then b else a)
  ⟨M, by
    have hnorm : a * star a + b * star b = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by rw [hq, one_pow]
      rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool] at hsq
      have h1 : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have h2 : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_add]
      exact_mod_cast hsq
    have hnorm' : star a * a + star b * b = 1 := by
      calc star a * a + star b * b = a * star a + b * star b := by ring
        _ = 1 := hnorm
    rw [Complex.star_def] at hnorm hnorm'
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
    have hxy : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
    rw [if_congr hxy rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [M, hy, hx]
    · linear_combination hnorm'
    · ring
    · ring
    · linear_combination hnorm⟩

private theorem singleQubitUnitFromState_ketZero (q : Qubits 1) (hq : ‖q‖ = 1) :
    unitaryEquiv (singleQubitUnitFromState q hq) (ketZero 1) = q := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct,
    Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
  simp only [ketZero_eq_ket, ket_apply, ↓reduceIte, mul_one, singleQubitUnitFromState,
    Matrix.of_apply]
  cases hy0 : y 0
  · have hyf : y = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hy0]
    simp [hyf]
  · have hyt : y = fun _ ↦ true := funext fun i ↦ by rw [Fin.eq_zero i, hy0]
    simp [hyt]

private noncomputable def tensorUnitaries {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun y x ↦ ∏ i : Fin n,
      (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ x i)
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    have hterm (z : Fin n → Bool) :
        Mᴴ y z * M z x = ∏ i : Fin n,
          ((U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ (fun _ ↦ y i) (fun _ ↦ z i) *
            (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z i) (fun _ ↦ x i)) := by
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
      change (starRingEnd ℂ) (∏ i, _) * (∏ i, _) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
    rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
      (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ (fun _ ↦ y i) (fun _ ↦ b) *
        (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x i)).symm]
    have h1q (i : Fin n) :
        (∑ b : Bool, (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ (fun _ ↦ y i) (fun _ ↦ b) *
            (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x i)) =
          if y i = x i then 1 else 0 := by
      have hU := congrArg (fun A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ ↦
          A (fun _ ↦ y i) (fun _ ↦ x i))
        (Matrix.mem_unitaryGroup_iff'.mp (U i).2)
      rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply] at hU
      have hiff : ((fun _ : Fin 1 ↦ y i) = fun _ ↦ x i) ↔ y i = x i :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      simpa [hiff, add_comm] using hU
    simp_rw [h1q]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra h; push Not at h; exact hyx (funext h)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])⟩

private theorem tensorUnitaries_prodTensor {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (Fin 1 → Bool) ℂ) (f : Fin n → Qubits 1) :
    unitaryEquiv (tensorUnitaries U) (prodTensor f) =
      prodTensor (fun i ↦ unitaryEquiv (U i) (f i)) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, prodTensor_apply]
  have hterm (x : Fin n → Bool) :
      (tensorUnitaries U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x * (prodTensor f).ofLp x =
        ∏ i : Fin n,
          (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ x i) *
            (f i).ofLp (fun _ ↦ x i) := by
    simp only [tensorUnitaries, Matrix.of_apply, prodTensor_apply, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ b) *
      (f i).ofLp (fun _ ↦ b)).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool]
  simp [add_comm]

/-- Lemma (`main.tex:836-838`): any complex subspace of `Qubits n` containing a nonempty open ball
in the product states must be the entire space `Qubits n`. -/
theorem lem_subspace_eq_top_of_contains_open_product {n : ℕ} (V : Submodule ℂ (Qubits n))
    {φ : Qubits n} (hφ : φ ∈ ProductStateSet n) {r : ℝ} (hr : 0 < r)
    (hsub : ProductStateSet n ∩ Metric.ball φ r ⊆ (V : Set (Qubits n))) :
    V = ⊤ := by
  rcases hφ with ⟨f, hf, rfl⟩
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    tensorUnitaries (fun i ↦ singleQubitUnitFromState (f i) (hf i))
  have hU0 : unitaryEquiv U (ketZero n) = prodTensor f := by
    rw [ketZero_eq_prodTensor n, tensorUnitaries_prodTensor]
    congr 1; funext i; exact singleQubitUnitFromState_ketZero (f i) (hf i)
  let V' : Submodule ℂ (Qubits n) := V.comap (unitaryEquiv U).toLinearMap
  have hV'_ball : ProductStateSet n ∩ Metric.ball (ketZero n) r ⊆ (V' : Set (Qubits n)) := by
    rintro ψ ⟨⟨g, hg, rfl⟩, hball⟩
    change unitaryEquiv U (prodTensor g) ∈ V
    apply hsub
    refine ⟨⟨fun i ↦ unitaryEquiv (singleQubitUnitFromState (f i) (hf i)) (g i),
      fun i ↦ by rw [LinearIsometryEquiv.norm_map, hg i], tensorUnitaries_prodTensor _ g⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hU0, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  let sBit (ε : ℝ) : Qubits 1 :=
    WithLp.toLp 2 fun x ↦ if x 0 then (Real.sin ε : ℂ) else (Real.cos ε : ℂ)
  have hsBit_norm (ε : ℝ) : ‖sBit ε‖ = 1 := by
    have hsq : ‖sBit ε‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
      simp only [sBit, Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      linarith [Real.sin_sq_add_cos_sq ε]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  let w (ε : ℝ) (b : Fin n → Bool) : Qubits n :=
    prodTensor (fun i ↦ if b i then sBit ε else ketZero 1)
  have hw_cont (b : Fin n → Bool) : Continuous (fun ε : ℝ ↦ w ε b) := by
    have hpi : Continuous (fun ε : ℝ ↦ (w ε b).ofLp) := by
      refine continuous_pi fun x ↦ ?_
      simp only [w, prodTensor_apply]
      have hprod_cont : ∀ S : Finset (Fin n),
          Continuous fun ε : ℝ ↦
            ∏ i ∈ S, (if b i then sBit ε else ketZero 1).ofLp (fun _ ↦ x i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i S hi ih =>
          simp_rw [Finset.prod_insert hi]
          refine Continuous.mul ?_ ih
          cases b i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact continuous_const
          · simp only [↓reduceIte, sBit]
            cases x i
            · exact Complex.continuous_ofReal.comp Real.continuous_cos
            · exact Complex.continuous_ofReal.comp Real.continuous_sin
      exact hprod_cont Finset.univ
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n → Bool ↦ ℂ)).comp hpi
  have hw_zero (b : Fin n → Bool) : w 0 b = ketZero n := by
    have hs0 : sBit 0 = ketZero 1 := by
      ext x
      cases hx : x 0
      · have hxf : x = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hx]
        simp [sBit, ketZero_eq_ket, ket_apply, hxf]
      · have hxt : x ≠ fun _ ↦ false := fun h ↦ by have := congrFun h 0; simp [hx] at this
        simp [sBit, ketZero_eq_ket, ket_apply, hx, hxt]
    have hweq : w 0 b = prodTensor (fun _ ↦ ketZero 1) := by
      simp [w, hs0]
    rw [hweq, ← ketZero_eq_prodTensor n]
  have hδ_ex : ∀ b : Fin n → Bool, ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → w ε b ∈ Metric.ball (ketZero n) r :=
    fun b ↦ by
      have hnhds : { ε : ℝ | w ε b ∈ Metric.ball (ketZero n) r } ∈ nhds (0 : ℝ) :=
        (hw_cont b).continuousAt.preimage_mem_nhds
          (by rw [hw_zero]; exact Metric.ball_mem_nhds _ hr)
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hsub_δ⟩
      exact ⟨δ, hδ, fun ε hε ↦ hsub_δ (by simpa [Real.dist_eq] using hε)⟩
  choose δ hδ_pos hδ_ball using hδ_ex
  let δmin : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δ)
  have hδmin_pos : 0 < δmin := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    exact fun b _ ↦ hδ_pos b
  let ε : ℝ := δmin / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_pi : ε < Real.pi := by
    have hle1 : ε ≤ 1 / 2 := by
      dsimp only [ε, δmin]
      linarith [min_le_left 1 (Finset.univ.inf' Finset.univ_nonempty δ)]
    linarith [Real.two_le_pi]
  have hsin_ne : (Real.sin ε : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt_pi).ne'
  have hw_in_V' (b : Fin n → Bool) : w ε b ∈ V' := by
    apply hV'_ball
    refine ⟨⟨fun i ↦ if b i then sBit ε else ketZero 1, fun i ↦ ?_, rfl⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact hsBit_norm ε
      · exact norm_ketZero 1
    · apply hδ_ball b
      rw [abs_of_pos hε_pos]
      have hle : δmin ≤ δ b :=
        (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ b))
      dsimp only [ε]
      linarith
  have hket_in_V' (x : Fin n → Bool) : ket x ∈ V' := by
    let coeff (xi bi : Bool) : ℂ :=
      if xi then (if bi then (Real.sin ε : ℂ)⁻¹ else -(Real.cos ε : ℂ) / (Real.sin ε : ℂ))
      else (if bi then 0 else 1)
    have hket_eq : ket x = ∑ b : Fin n → Bool, (∏ i : Fin n, coeff (x i) (b i)) • w ε b := by
      ext y
      rw [ket_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w, prodTensor_apply,
        ← Finset.prod_mul_distrib]
      rw [(Fintype.prod_sum fun (i : Fin n) (bi : Bool) ↦
        coeff (x i) bi * (if bi then sBit ε else ketZero 1).ofLp (fun _ ↦ y i)).symm]
      have htf : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
        have := congrFun h 0; simp at this
      have h1q (i : Fin n) :
          (∑ bi : Bool, coeff (x i) bi *
              (if bi then sBit ε else ketZero 1).ofLp (fun _ ↦ y i)) =
            if y i = x i then 1 else 0 := by
        rw [Fintype.sum_bool]
        cases hxi : x i <;> cases hyi : y i <;>
          simp only [coeff, sBit, ketZero_eq_ket, ket_apply, ↓reduceIte, Bool.false_eq_true,
            Bool.true_eq_false, htf, mul_one, mul_zero, zero_mul, add_zero, zero_add]
        · rw [div_eq_mul_inv]; ring
        · exact inv_mul_cancel₀ hsin_ne
      simp_rw [h1q]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        have hex : ∃ i : Fin n, y i ≠ x i := by
          by_contra h; push Not at h; exact hyx (funext h)
        rcases hex with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hket_eq]
    exact Submodule.sum_mem V' fun b _ ↦ Submodule.smul_mem V' _ (hw_in_V' b)
  have hV'_top : V' = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← sum_smul_ket v]
    exact Submodule.sum_mem V' fun x _ ↦ Submodule.smul_mem V' (v.ofLp x) (hket_in_V' x)
  rw [eq_top_iff]
  intro v _
  have hmem : unitaryEquiv U⁻¹ v ∈ V' := by rw [hV'_top]; trivial
  change unitaryEquiv U (unitaryEquiv U⁻¹ v) ∈ V at hmem
  rwa [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one] at hmem

/-! ### Openness, Density, and Existence of Rank-`2^n` Product States (`main.tex:820-870`) -/

/-- The subset of `n`-qubit product states having maximal exact stabilizer rank `2^n`
(`main.tex:259-261, 856-858`). -/
def maxRankProductStates (n : ℕ) : Set (ProductStateSet n) :=
  { ψ : ProductStateSet n | stabilizerRank ψ.1 = 2 ^ n }

/-- Theorem `thm_product_state_dense` (`main.tex:259-261, 856-858`): product states with exact
stabilizer rank `2^n` form an open and dense subset of the set of product states. -/
theorem thm_product_state_dense (n : ℕ) :
    IsOpen (maxRankProductStates n) ∧ Dense (maxRankProductStates n) := by
  let k : ℕ := 2 ^ n - 1
  have hk_le : k ≤ 2 ^ n := Nat.sub_le _ _
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hrank_eq_iff (ψ : Qubits n) :
      stabilizerRank ψ = 2 ^ n ↔ ψ ∉ ⋃ A ∈ VkSpaces n k, (A : Set (Qubits n)) := by
    have hle2n : stabilizerRank ψ ≤ 2 ^ n :=
      stabilizerRank_le_of_hasStabilizerDecomp (hasStabilizerDecomp_two_pow ψ)
    simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
    rw [← not_iff_not]
    simp only [not_forall, not_not, exists_prop]
    rw [← stabilizerRank_le_iff_exists_mem_VkSpaces hk_le]
    omega
  have hopen : IsOpen (maxRankProductStates n) := by
    have hclosed : IsClosed (⋃ A ∈ VkSpaces n k, (A : Set (Qubits n))) :=
      (VkSpaces_finite n k).isClosed_biUnion fun A _ ↦ A.isClosed_of_finiteDimensional
    have hpre : maxRankProductStates n =
        Subtype.val ⁻¹' (⋃ A ∈ VkSpaces n k, (A : Set (Qubits n)))ᶜ := by
      ext ⟨ψ, hψ⟩
      simp only [maxRankProductStates, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
      exact hrank_eq_iff ψ
    rw [hpre]
    exact hclosed.isOpen_compl.preimage continuous_subtype_val
  have hdense : Dense (maxRankProductStates n) := by
    rw [Metric.dense_iff]
    rintro ⟨φ, hφ⟩ ε hε
    by_contra hnone
    push Not at hnone
    let B₁ : Set (Qubits n) := ProductStateSet n ∩ Metric.ball φ ε
    have hB₁_ne : B₁.Nonempty := ⟨φ, hφ, Metric.mem_ball_self hε⟩
    have hB₁_cov : ∀ b ∈ B₁, ∃ A ∈ VkSpaces n k, b ∈ A := by
      intro b hb
      have hnot_max : stabilizerRank b ≠ 2 ^ n := by
        intro hmax
        have hmem : (⟨b, hb.1⟩ : ProductStateSet n) ∈
            Metric.ball (⟨φ, hφ⟩ : ProductStateSet n) ε ∩ maxRankProductStates n :=
          ⟨hb.2, hmax⟩
        exact Set.eq_empty_iff_forall_notMem.mp hnone ⟨b, hb.1⟩ hmem
      have hle2n : stabilizerRank b ≤ 2 ^ n :=
        stabilizerRank_le_of_hasStabilizerDecomp (hasStabilizerDecomp_two_pow b)
      exact (stabilizerRank_le_iff_exists_mem_VkSpaces hk_le b).mp (by omega)
    let dims : Set ℕ := (fun b ↦ Module.finrank ℂ (minWkSpace n k b)) '' B₁
    have hdims_ne : dims.Nonempty := hB₁_ne.image _
    have hdims_fin : dims.Finite := by
      refine (Set.finite_le_nat k).subset ?_
      rintro _ ⟨b, hb, rfl⟩
      exact finrank_le_of_mem_WkSpaces (obs_minWkSpace (hB₁_cov b hb)).1
    obtain ⟨dmax, ⟨φ', hφ'B₁, hdmax_eq⟩, hdmax_ge⟩ :=
      Set.exists_max_image dims id hdims_fin hdims_ne
    have hmax_B₁ : ∀ b ∈ B₁, minWkSpace n k φ' ≤ minWkSpace n k b →
        minWkSpace n k b = minWkSpace n k φ' := by
      intro b hb hle
      have hfin_le :
          Module.finrank ℂ (minWkSpace n k b) ≤ Module.finrank ℂ (minWkSpace n k φ') := by
        dsimp only at hdmax_eq
        rw [hdmax_eq]
        exact hdmax_ge _ ⟨b, hb, rfl⟩
      exact (Submodule.eq_of_le_of_finrank_le hle hfin_le).symm
    let avoidSet : Set (Qubits n) :=
      (⋃ A ∈ { A ∈ VkSpaces n k | φ' ∉ A }, (A : Set (Qubits n)))ᶜ ∩ Metric.ball φ ε
    have havoid_open : IsOpen avoidSet := by
      have hfin_av : ({ A ∈ VkSpaces n k | φ' ∉ A }).Finite :=
        (VkSpaces_finite n k).subset fun A hA ↦ hA.1
      have hclosed : IsClosed (⋃ A ∈ { A ∈ VkSpaces n k | φ' ∉ A }, (A : Set (Qubits n))) :=
        hfin_av.isClosed_biUnion fun A _ ↦ A.isClosed_of_finiteDimensional
      exact hclosed.isOpen_compl.inter Metric.isOpen_ball
    have hφ'_in_avoid : φ' ∈ avoidSet := by
      refine ⟨?_, hφ'B₁.2⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, not_exists]
      intro A hA
      exact hA.2
    rcases Metric.isOpen_iff.mp havoid_open φ' hφ'_in_avoid with ⟨r, hr, hr_sub⟩
    let B₂ : Set (Qubits n) := ProductStateSet n ∩ Metric.ball φ' r
    have hB₂_sub_B₁ : B₂ ⊆ B₁ := fun b hb ↦ ⟨hb.1, (hr_sub hb.2).2⟩
    have hB₂_avoid : ∀ A ∈ VkSpaces n k, φ' ∉ A → ∀ b ∈ B₂, b ∉ A := by
      intro A hA hnot b hb hbA
      have hcomp := (hr_sub hb.2).1
      simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, not_exists] at hcomp
      exact hcomp A ⟨hA, hnot⟩ hbA
    have hB₂_sub_W : B₂ ⊆ (minWkSpace n k φ' : Set (Qubits n)) :=
      lem_ball_subset_minWkSpace hB₂_sub_B₁ hB₁_cov hmax_B₁ hB₂_avoid
    have hW_top : minWkSpace n k φ' = ⊤ :=
      lem_subspace_eq_top_of_contains_open_product (minWkSpace n k φ') hφ'B₁.1 hr hB₂_sub_W
    have hfin_le : Module.finrank ℂ (minWkSpace n k φ') ≤ k :=
      finrank_le_of_mem_WkSpaces (obs_minWkSpace (hB₁_cov φ' hφ'B₁)).1
    have htop_fin : Module.finrank ℂ (minWkSpace n k φ') = 2 ^ n := by
      rw [hW_top, finrank_top, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    omega
  exact ⟨hopen, hdense⟩

/-- Theorem `thm_product_state_exist` (`main.tex:820-822`): for every `n`, there exists an `n`-qubit
product state whose exact stabilizer rank is `2^n`. -/
theorem thm_product_state_exist (n : ℕ) :
    ∃ ψ : Qubits n, IsProductState ψ ∧ stabilizerRank ψ = 2 ^ n := by
  have : Nonempty (ProductStateSet n) := ⟨⟨ketZero n, ketZero_mem_productStateSet n⟩⟩
  rcases (thm_product_state_dense n).2.nonempty with ⟨⟨ψ, hψ⟩, hrank⟩
  exact ⟨ψ, hψ, hrank⟩

end Papers.arxiv_2503_04101

end
