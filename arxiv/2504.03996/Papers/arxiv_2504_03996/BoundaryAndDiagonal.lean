module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.PatakiAndCP

import Mathlib.Analysis.Convex.Combination

/-!
# Boundary, Diagonal, and Duplicate-Column Tightness for QSMB

This module formalizes Sections 2.3, 6.2, and 6.3 of Burer, Natarajan, and Willemsen
(`arXiv:2504.03996v3`):

- `Papers.arxiv_2504_03996.nearly_maximal_all_diag_mem_cpBoxCone` and
  `Papers.arxiv_2504_03996.nearly_maximal_one_diag_mem_cpBoxCone`: Lemma
  `\label{lem:nearly_maximal_combined}`, proving complete positivity in `\mathcal{CP}(\mathcal{J})`
  when all strictly upper RLT inequalities are active and at most one diagonal inequality is
  inactive.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_all_diag_active`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_nearly_maximal`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_diag_or_nearly_maximal`, and
  `Papers.arxiv_2504_03996.pro_diag`: Proposition `\label{pro:diag}`.
- `Papers.arxiv_2504_03996.cols_eq_of_isSLowerActive`: Lemma
  `\label{lem:lower_active_duplicate}`, showing an active strictly lower RLT inequality forces
  two columns of `borderedMatrix x X` to coincide.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_exists_isSLowerActive`: Proposition
  `\label{pro:at_least_one_strictly_lower}`, reducing dimension by merging duplicate coordinates.

Every result is proved `sorry`-free under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section Helpers

private lemma mulVec_single_one {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (a b : α) :
    (M *ᵥ Pi.single b 1) a = M a b := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : (∑ c : α, M a c * if c = b then (1 : ℝ) else 0) =
      ∑ c : α, if c = b then M a b else 0 :=
    Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c = b <;> simp [hc]
  rw [h1, Finset.sum_ite_eq']
  simp

private lemma single_one_dotProduct {α : Type*} [Fintype α] [DecidableEq α]
    (b : α) (f : α → ℝ) :
    (Pi.single b (1 : ℝ)) ⬝ᵥ f = f b := by
  simp only [dotProduct, Pi.single_apply]
  have h1 : (∑ a : α, (if a = b then (1 : ℝ) else 0) * f a) =
      ∑ a : α, if a = b then f b else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a = b <;> simp [ha]
  rw [h1, Finset.sum_ite_eq']
  simp

private lemma dotProduct_vecMulVec_self {α : Type*} [Fintype α] (v w : α → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma mulVec_eq_zero_of_quadForm_eq_zero_fintype {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) {v : α → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ := M.submatrix e.symm e.symm
  let v' : Fin (Fintype.card α) → ℝ := v ∘ e.symm
  have hM' : M'.PosSemidef := hM.submatrix e.symm
  have hmul' : ∀ k, (M' *ᵥ v') k = (M *ᵥ v) (e.symm k) := fun k ↦ by
    simp only [M', v', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact e.symm.sum_comp fun b ↦ M (e.symm k) b * v b
  have hv' : v' ⬝ᵥ (M' *ᵥ v') = 0 := by
    simp only [dotProduct, hmul', v', Function.comp_apply]
    rw [e.symm.sum_comp fun a ↦ v a * (M *ᵥ v) a]
    exact hv
  have h0' := mulVec_eq_zero_of_quadForm_eq_zero hM' hv'
  ext a
  have ha := congrFun h0' (e a)
  rw [hmul', Equiv.symm_apply_apply] at ha
  exact ha

end Helpers

section NearlyMaximalCP

private lemma telescope_fin_prefix_sub (t : ℕ → ℝ) :
    ∀ (n r : ℕ), r ≤ n →
      (∑ k : Fin (n + 1), if k.1 ≤ r then t (k.1 + 1) - t k.1 else 0) = t (r + 1) - t 0
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | n + 1, r, hr => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hrn : r = n + 1
    · subst hrn
      have hsub : (∑ k : Fin (n + 1), if k.1 ≤ n + 1 then t (k.1 + 1) - t k.1 else 0) =
          ∑ k : Fin (n + 1), if k.1 ≤ n then t (k.1 + 1) - t k.1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hk1 : k.1 ≤ n + 1 := by omega
          have hk2 : k.1 ≤ n := by omega
          simp [hk1, hk2]
      rw [hsub, telescope_fin_prefix_sub t n n le_rfl]
      simp only [le_refl, ite_true]
      ring
    · have hr' : r ≤ n := by omega
      have hnot : ¬ n + 1 ≤ r := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero,
        telescope_fin_prefix_sub t n r hr']

private def prefixStep {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  if _ : m = 0 then 0 else if _ : m ≤ n then x ⟨m - 1, by omega⟩ else 1

private lemma prefixStep_zero {n : ℕ} (x : Fin n → ℝ) : prefixStep x 0 = 0 := by
  simp [prefixStep]

private lemma prefixStep_succ_last {n : ℕ} (x : Fin n → ℝ) : prefixStep x (n + 1) = 1 := by
  simp [prefixStep]

private lemma prefixStep_succ_of_lt {n : ℕ} (x : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    prefixStep x (m + 1) = x ⟨m, hm⟩ := by
  have h2 : m + 1 ≤ n := hm
  simp [prefixStep, h2]

private lemma prefixStep_le_succ {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitBox n)
    (hmono : Monotone x) (m : ℕ) :
    prefixStep x m ≤ prefixStep x (m + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [prefixStep_zero]
    by_cases h0n : 0 < n
    · rw [prefixStep_succ_of_lt x h0n]; exact (mem_unitBox_iff.mp hx ⟨0, h0n⟩).1
    · have hn0 : n = 0 := by omega
      subst hn0; rw [prefixStep_succ_last]; exact zero_le_one
  · by_cases hm1n : m + 1 ≤ n
    · have hmn : m ≤ n := by omega
      have h1 : prefixStep x m = x ⟨m - 1, by omega⟩ := by simp [prefixStep, hm0, hmn]
      rw [h1, prefixStep_succ_of_lt x hm1n]; exact hmono (Fin.mk_le_mk.mpr (by omega))
    · by_cases hmn : m ≤ n
      · have h1 : prefixStep x m = x ⟨m - 1, by omega⟩ := by simp [prefixStep, hm0, hmn]
        have hm_eq : m = n := by omega
        subst hm_eq; rw [h1, prefixStep_succ_last]; exact (mem_unitBox_iff.mp hx ⟨m -
          1, by omega⟩).2
      · have h1 : prefixStep x m = 1 := by simp [prefixStep, hm0, hmn]
        have h2 : prefixStep x (m + 1) = 1 := by
          have hn2 : ¬ m + 1 ≤ n := hm1n; simp [prefixStep, hn2]
        rw [h1, h2]

/-- **Lemma `\label{lem:nearly_maximal_combined}` (part 1, `main1.tex:2314–2316`)**: When `x` is
sorted in `[0, 1]^n`, `X` is symmetric, and all s-upper and diagonal RLT inequalities are active,
`borderedMatrix x X ∈ cpBoxCone n` (without assuming `borderedMatrix x X ⪰ 0`). -/
theorem nearly_maximal_all_diag_mem_cpBoxCone {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hx_box : x ∈ unitBox n) (hmono : Monotone x)
    (hX_symm : X.IsSymm) (hupper : ∀ i j : Fin n, i < j → IsSUpperActive x X i j)
    (hdiag : ∀ i : Fin n, IsDiagActive x X i) :
    borderedMatrix x X ∈ cpBoxCone n := by
  let t : ℕ → ℝ := prefixStep x
  let w : Fin (n + 1) → ℝ := fun k ↦ t (k.1 + 1) - t k.1
  let v : Fin (n + 1) → (Unit ⊕ Fin n → ℝ) := fun k ↦
    Sum.elim (fun _ ↦ 1) (fun i ↦ if k.1 ≤ i.1 then 1 else 0)
  have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w k := fun k _ ↦
    sub_nonneg.mpr (prefixStep_le_succ hx_box hmono k.1)
  have hw1 : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))), w k = 1 := by
    have heq : (∑ k : Fin (n + 1), w k) =
        ∑ k : Fin (n + 1), if k.1 ≤ n then t (k.1 + 1) - t k.1 else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : k.1 ≤ n := by omega
        dsimp [w]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [heq, telescope_fin_prefix_sub t n n le_rfl]
    simp [t, prefixStep_succ_last, prefixStep_zero]
  have hv_cone : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      Matrix.vecMulVec (v k) (v k) ∈ cpBoxCone n := fun k _ ↦
    vecMulVec_mem_cpBoxCone (mem_homogUnitBoxCone_iff.mpr ⟨zero_le_one, fun i ↦ by
      dsimp [v]; split_ifs <;> norm_num⟩)
  have hsum : (∑ k : Fin (n + 1), w k • Matrix.vecMulVec (v k) (v k)) =
      borderedMatrix x X := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simpa [v] using hw1
    · have heq : (∑ k : Fin (n + 1), w k * (v k (Sum.inl ()) * v k (Sum.inr j))) =
          ∑ k : Fin (n + 1), if k.1 ≤ j.1 then t (k.1 + 1) - t k.1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [v, w]; split_ifs <;> ring
      rw [heq, telescope_fin_prefix_sub t n j.1 (by omega)]
      simp [t, prefixStep_zero, prefixStep_succ_of_lt x j.2]
    · have heq : (∑ k : Fin (n + 1), w k * (v k (Sum.inr i) * v k (Sum.inl ()))) =
          ∑ k : Fin (n + 1), if k.1 ≤ i.1 then t (k.1 + 1) - t k.1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [v, w]; split_ifs <;> ring
      rw [heq, telescope_fin_prefix_sub t n i.1 (by omega)]
      simp [t, prefixStep_zero, prefixStep_succ_of_lt x i.2]
    · have heq : (∑ k : Fin (n + 1), w k * (v k (Sum.inr i) * v k (Sum.inr j))) =
          ∑ k : Fin (n + 1), if k.1 ≤ min i.1 j.1 then t (k.1 + 1) - t k.1 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [v, w]
        by_cases hki : k.1 ≤ i.1 <;> by_cases hkj : k.1 ≤ j.1
        · simp [hki, hkj, le_min hki hkj]
        · have hm : ¬ k.1 ≤ min i.1 j.1 := fun h ↦ hkj (le_trans h (min_le_right _ _))
          simp [hki, hkj, hm]
        · have hm : ¬ k.1 ≤ min i.1 j.1 := fun h ↦ hki (le_trans h (min_le_left _ _))
          simp [hki, hkj, hm]
        · have hm : ¬ k.1 ≤ min i.1 j.1 := fun h ↦ hki (le_trans h (min_le_left _ _))
          simp [hki, hkj, hm]
      rw [heq, telescope_fin_prefix_sub t n (min i.1 j.1) (by omega)]
      simp only [t, prefixStep_zero, sub_zero, prefixStep_succ_of_lt x (by omega : min i.1 j.1 < n),
        borderedMatrix_apply₂₂]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hmk : (⟨min i.1 j.1, by omega⟩ : Fin n) = i :=
          Fin.ext (min_eq_left (Fin.le_def.mp hij.le))
        rw [hmk, (isSUpperActive_iff.mp (hupper i j hij)).2]
      · simp [isDiagActive_iff.mp (hdiag i)]
      · have hmk : (⟨min i.1 j.1, by omega⟩ : Fin n) = j :=
          Fin.ext (min_eq_right (Fin.le_def.mp hji.le))
        rw [hmk, hX_symm.apply j i, (isSUpperActive_iff.mp (hupper j i hji)).2]
  rw [← hsum]
  exact (convex_cpBoxCone n).sum_mem hw0 hw1 hv_cone

private lemma nearly_maximal_one_diag_dim_one {x : Fin 1 → ℝ}
    {X : Matrix (Fin 1) (Fin 1) ℝ} (hfeas : (x, X) ∈ qsmbSDPFeasible 1)
    (hj_lt : X 0 0 < x 0) :
    borderedMatrix x X ∈ cpBoxCone 1 := by
  have hx_box := (mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)) 0
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hx_sq : x 0 ^ 2 ≤ X 0 0 := by
    have h := hschur.diag_nonneg (i := 0)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    nlinarith [sq (x 0)]
  have hx_lt1 : x 0 < 1 := by
    by_contra hge
    have hx1 : x 0 = 1 := le_antisymm hx_box.2 (not_lt.mp hge)
    nlinarith
  have h1x_pos : 0 < 1 - x 0 := sub_pos.mpr hx_lt1
  have h1x_ne : 1 - x 0 ≠ 0 := h1x_pos.ne'
  let d : ℝ := 1 - 2 * x 0 + X 0 0
  have hd_pos : 0 < d := by have := sq_pos_of_pos h1x_pos; dsimp [d]; nlinarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  let ε : ℝ := (X 0 0 - x 0 ^ 2) / d
  have hε0 : 0 ≤ ε := div_nonneg (sub_nonneg.mpr hx_sq) hd_pos.le
  have h1ε_eq : 1 - ε = (1 - x 0) ^ 2 / d := by dsimp [ε]; field_simp [hd_ne]; dsimp [d]; ring
  have h1ε0 : 0 ≤ 1 - ε := by rw [h1ε_eq]; positivity
  let e : Unit ⊕ Fin 1 → ℝ := fun _ ↦ 1
  let v : Unit ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ (x 0 - X 0 0) / (1 - x 0))
  have he_cone : e ∈ homogUnitBoxCone 1 :=
    mem_homogUnitBoxCone_iff.mpr ⟨zero_le_one, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hv_cone : v ∈ homogUnitBoxCone 1 := by
    refine mem_homogUnitBoxCone_iff.mpr ⟨zero_le_one, fun i ↦ ?_⟩
    obtain rfl := Fin.fin_one_eq_zero i
    dsimp [v]
    refine ⟨div_nonneg (sub_nonneg.mpr hj_lt.le) h1x_pos.le, ?_⟩
    rw [div_le_one h1x_pos]; linarith [sq_nonneg (1 - x 0)]
  have hdecomp : ε • Matrix.vecMulVec e e + (1 - ε) • Matrix.vecMulVec v v =
      borderedMatrix x X := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k
    · simp [e, v, Matrix.vecMulVec_apply]
    · obtain rfl := Fin.fin_one_eq_zero k
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        borderedMatrix_apply₁₂, e, v, Sum.elim_inl, Sum.elim_inr]
      dsimp [ε]; field_simp [hd_ne, h1x_ne]; dsimp [d]; ring
    · obtain rfl := Fin.fin_one_eq_zero i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        borderedMatrix_apply₂₁, e, v, Sum.elim_inl, Sum.elim_inr]
      dsimp [ε]; field_simp [hd_ne, h1x_ne]; dsimp [d]; ring
    · obtain rfl := Fin.fin_one_eq_zero i; obtain rfl := Fin.fin_one_eq_zero k
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        borderedMatrix_apply₂₂, e, v, Sum.elim_inr]
      dsimp [ε]; field_simp [hd_ne, h1x_ne]; dsimp [d]; ring
  rw [← hdecomp]
  exact (convex_cpBoxCone 1) (vecMulVec_mem_cpBoxCone he_cone) (vecMulVec_mem_cpBoxCone hv_cone)
    hε0 h1ε0 (by ring)

private def padIdx {m : ℕ} : Unit ⊕ Fin (m + 1) → Option (Unit ⊕ Fin m)
  | Sum.inl () => some (Sum.inl ())
  | Sum.inr k => Fin.cases none (fun i ↦ some (Sum.inr i)) k

private def padZeroTopLeft {m : ℕ} :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ →ₗ[ℝ]
      Matrix (Unit ⊕ Fin (m + 1)) (Unit ⊕ Fin (m + 1)) ℝ where
  toFun M := Matrix.of fun a b ↦ match padIdx a, padIdx b with
    | some p, some q => M p q
    | _, _ => 0
  map_add' A B := by
    ext a b
    simp only [Matrix.add_apply, Matrix.of_apply]
    generalize padIdx a = pa; generalize padIdx b = pb
    cases pa <;> cases pb <;> simp
  map_smul' c A := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
    generalize padIdx a = pa; generalize padIdx b = pb
    cases pa <;> cases pb <;> simp

private lemma padZeroTopLeft_mem_cpBoxCone {m : ℕ}
    {M : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ} (hM : M ∈ cpBoxCone m) :
    padZeroTopLeft M ∈ cpBoxCone (m + 1) := by
  rw [cpBoxCone_def] at hM ⊢
  have hsub : padZeroTopLeft '' {N | ∃ y ∈ homogUnitBoxCone m, N = Matrix.vecMulVec y y} ⊆
      {N | ∃ y ∈ homogUnitBoxCone (m + 1), N = Matrix.vecMulVec y y} := by
    rintro _ ⟨N, ⟨y, hy, rfl⟩, rfl⟩
    let y' : Unit ⊕ Fin (m + 1) → ℝ := fun a ↦ match padIdx a with | some p => y p | none => 0
    have hy_m := mem_homogUnitBoxCone_iff.mp hy
    have hy' : y' ∈ homogUnitBoxCone (m + 1) := by
      refine mem_homogUnitBoxCone_iff.mpr ⟨hy_m.1, fun k ↦ ?_⟩
      refine Fin.cases ?_ ?_ k
      · simp [y', padIdx, hy_m.1]
      · intro i; simpa [y', padIdx] using hy_m.2 i
    refine ⟨y', hy', ?_⟩
    ext a b
    change (match padIdx a, padIdx b with
      | some p, some q => Matrix.vecMulVec y y p q | _, _ => 0) = y' a * y' b
    dsimp [y']
    generalize padIdx a = pa; generalize padIdx b = pb
    cases pa <;> cases pb <;> simp [Matrix.vecMulVec_apply]
  have hmem : padZeroTopLeft M ∈
      convexHull ℝ (padZeroTopLeft ''
        {N | ∃ y ∈ homogUnitBoxCone m, N = Matrix.vecMulVec y y}) := by
    rw [← LinearMap.image_convexHull]; exact ⟨M, hM, rfl⟩
  exact convexHull_mono hsub hmem

private lemma padZeroTopLeft_quadForm {m : ℕ} (M : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ)
    (w : Unit ⊕ Fin m → ℝ) :
    let t := w (Sum.inl ())
    let v : Fin m → ℝ := fun i ↦ w (Sum.inr i)
    let u : Unit ⊕ Fin (m + 1) → ℝ :=
      Sum.elim (fun _ ↦ t) (Fin.cases (-(t + ∑ i : Fin m, v i)) v)
    u ⬝ᵥ (padZeroTopLeft M *ᵥ u) = w ⬝ᵥ (M *ᵥ w) := by
  intro t v u
  have hrow : ∀ a : Fin m,
      (padZeroTopLeft M *ᵥ u) (Sum.inr a.succ) = (M *ᵥ w) (Sum.inr a) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, Fin.sum_univ_succ]
    simp [padZeroTopLeft, padIdx, u, v, t]
  have hrow0 : (padZeroTopLeft M *ᵥ u) (Sum.inl ()) = (M *ᵥ w) (Sum.inl ()) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, Fin.sum_univ_succ]
    simp [padZeroTopLeft, padIdx, u, v, t]
  have hrow_z : (padZeroTopLeft M *ᵥ u) (Sum.inr 0) = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    change (match padIdx (Sum.inr (0 : Fin (m + 1))), padIdx b with
      | some p, some q => M p q | _, _ => 0) * u b = 0
    simp [padIdx]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
  rw [hrow0, Fin.sum_univ_succ, hrow_z, mul_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]; rfl

private def dupLastProj (m : ℕ) : Unit ⊕ Fin (m + 2) → Unit ⊕ Fin (m + 1) :=
  Sum.elim (fun _ ↦ Sum.inl ()) (Fin.lastCases (Sum.inl ()) Sum.inr)

private def dupLastLinear (m : ℕ) :
    Matrix (Unit ⊕ Fin (m + 1)) (Unit ⊕ Fin (m + 1)) ℝ →ₗ[ℝ]
      Matrix (Unit ⊕ Fin (m + 2)) (Unit ⊕ Fin (m + 2)) ℝ where
  toFun M := M.submatrix (dupLastProj m) (dupLastProj m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dupLastLinear_mem_cpBoxCone {m : ℕ}
    {M : Matrix (Unit ⊕ Fin (m + 1)) (Unit ⊕ Fin (m + 1)) ℝ} (hM : M ∈ cpBoxCone (m + 1)) :
    dupLastLinear m M ∈ cpBoxCone (m + 2) := by
  rw [cpBoxCone_def] at hM ⊢
  have hsub : dupLastLinear m ''
      {N | ∃ y ∈ homogUnitBoxCone (m + 1), N = Matrix.vecMulVec y y} ⊆
      {N | ∃ y ∈ homogUnitBoxCone (m + 2), N = Matrix.vecMulVec y y} := by
    rintro _ ⟨N, ⟨y, hy, rfl⟩, rfl⟩
    have hy_m := mem_homogUnitBoxCone_iff.mp hy
    refine ⟨y ∘ dupLastProj m, mem_homogUnitBoxCone_iff.mpr ⟨hy_m.1, fun k ↦ ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ ?_ k
      · simp [dupLastProj, hy_m.1]
      · intro i; simpa [dupLastProj] using hy_m.2 i
    · ext a b
      change (Matrix.vecMulVec y y).submatrix (dupLastProj m) (dupLastProj m) a b = _
      simp [Matrix.vecMulVec_apply]
  have hmem : dupLastLinear m M ∈
      convexHull ℝ (dupLastLinear m ''
        {N | ∃ y ∈ homogUnitBoxCone (m + 1), N = Matrix.vecMulVec y y}) := by
    rw [← LinearMap.image_convexHull]; exact ⟨M, hM, rfl⟩
  exact convexHull_mono hsub hmem

private lemma nearly_maximal_one_diag_j_ne_zero {m : ℕ}
    (ih : ∀ {x' : Fin m → ℝ} {X' : Matrix (Fin m) (Fin m) ℝ},
      (x', X') ∈ qsmbSDPFeasible m → Monotone x' →
      (∀ i k : Fin m, i < k → IsSUpperActive x' X' i k) →
      ∀ {j' : Fin m}, (∀ i : Fin m, i ≠ j' → IsDiagActive x' X' i) →
      X' j' j' < x' j' → borderedMatrix x' X' ∈ cpBoxCone m)
    {x : Fin (m + 1) → ℝ} {X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible (m + 1)) (hmono : Monotone x)
    (hupper : ∀ i k : Fin (m + 1), i < k → IsSUpperActive x X i k)
    {j : Fin (m + 1)} (hj0 : j ≠ 0)
    (hdiag : ∀ i : Fin (m + 1), i ≠ j → IsDiagActive x X i) (hj_lt : X j j < x j) :
    borderedMatrix x X ∈ cpBoxCone (m + 1) := by
  have hx_box := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hfeas.2.isHermitian
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hx0_lt1 : x 0 < 1 := by
    by_contra hge
    have hx0_eq1 : x 0 = 1 := le_antisymm (hx_box 0).2 (not_lt.mp hge)
    have hxj_eq1 : x j = 1 := le_antisymm (hx_box j).2 (hx0_eq1 ▸ hmono (Fin.zero_le j))
    have hdiag_j : x j ^ 2 ≤ X j j := by
      have h := hschur.diag_nonneg (i := j)
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
      nlinarith [sq (x j)]
    nlinarith
  have h1x0_pos : 0 < 1 - x 0 := sub_pos.mpr hx0_lt1
  have h1x0_ne : 1 - x 0 ≠ 0 := h1x0_pos.ne'
  have hX00 : X 0 0 = x 0 := isDiagActive_iff.mp (hdiag 0 hj0.symm)
  have hX0_row : ∀ i : Fin m, X 0 i.succ = x 0 := fun i ↦
    (isSUpperActive_iff.mp (hupper 0 i.succ (Fin.succ_pos i))).2
  have hX0_col : ∀ i : Fin m, X i.succ 0 = x 0 := fun i ↦ by
    rw [hX_symm.apply 0 i.succ, hX0_row i]
  let x' : Fin m → ℝ := fun i ↦ (x i.succ - x 0) / (1 - x 0)
  let X' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦ (X i.succ k.succ - x 0) / (1 - x 0)
  let e : Unit ⊕ Fin (m + 1) → ℝ := fun _ ↦ 1
  have he_cone : e ∈ homogUnitBoxCone (m + 1) :=
    mem_homogUnitBoxCone_iff.mpr ⟨zero_le_one, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hdecomp : borderedMatrix x X =
      x 0 • Matrix.vecMulVec e e + (1 - x 0) • padZeroTopLeft (borderedMatrix x' X') := by
    ext a b
    rcases a with u | p <;> rcases b with v | q
    · cases u; cases v; simp [e, Matrix.vecMulVec_apply, padZeroTopLeft, padIdx]
    · cases u
      refine Fin.cases ?_ ?_ q
      · simp [e, Matrix.vecMulVec_apply, padZeroTopLeft, padIdx]
      · intro i
        simp only [borderedMatrix_apply₁₂, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, mul_one, padZeroTopLeft, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.of_apply, padIdx, Fin.cases_succ, borderedMatrix_apply₁₂, x', e]
        field_simp [h1x0_ne]; ring
    · cases v
      refine Fin.cases ?_ ?_ p
      · simp [e, Matrix.vecMulVec_apply, padZeroTopLeft, padIdx]
      · intro i
        simp only [borderedMatrix_apply₂₁, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, mul_one, padZeroTopLeft, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.of_apply, padIdx, Fin.cases_succ, borderedMatrix_apply₂₁, x', e]
        field_simp [h1x0_ne]; ring
    · refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ ?_ q) p
      · refine Fin.cases ?_ ?_ q <;>
          simp [e, Matrix.vecMulVec_apply, padZeroTopLeft, padIdx, hX00, hX0_row]
      · simp [e, Matrix.vecMulVec_apply, padZeroTopLeft, padIdx, hX0_col i]
      · intro k
        simp only [borderedMatrix_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, mul_one, padZeroTopLeft, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.of_apply, padIdx, Fin.cases_succ, X', e]
        field_simp [h1x0_ne]; ring
  have hX'_symm : X'.IsSymm := by ext i k; simp [X', hX_symm.apply k.succ i.succ]
  have hpsd' : (borderedMatrix x' X').PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_borderedMatrix_iff.mpr hX'_symm, fun w ↦ ?_⟩
    let t := w (Sum.inl ())
    let v : Fin m → ℝ := fun i ↦ w (Sum.inr i)
    let u : Unit ⊕ Fin (m + 1) → ℝ :=
      Sum.elim (fun _ ↦ t) (Fin.cases (-(t + ∑ i : Fin m, v i)) v)
    have heu : e ⬝ᵥ u = 0 := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, e,
        u, Sum.elim_inl, Sum.elim_inr, one_mul, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
      ring
    have hu_vv : u ⬝ᵥ (Matrix.vecMulVec e e *ᵥ u) = 0 := by
      rw [dotProduct_vecMulVec_self, heu]; ring
    have hu_Y : 0 ≤ u ⬝ᵥ (borderedMatrix x X *ᵥ u) := by
      simpa only [star_trivial] using hfeas.2.dotProduct_mulVec_nonneg u
    have hsplit : u ⬝ᵥ (borderedMatrix x X *ᵥ u) =
        x 0 * (u ⬝ᵥ (Matrix.vecMulVec e e *ᵥ u)) +
          (1 - x 0) * (u ⬝ᵥ (padZeroTopLeft (borderedMatrix x' X') *ᵥ u)) := by
      rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hu_vv, mul_zero, zero_add, padZeroTopLeft_quadForm] at hsplit
    rw [hsplit] at hu_Y
    simp only [star_trivial]; nlinarith
  have hfeas' : (x', X') ∈ qsmbSDPFeasible m := ⟨fun i k ↦ by
    dsimp [x', X']
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hfeas.1 i.succ k.succ) (x 0)) h1x0_pos.le,
    hpsd'⟩
  have hmono' : Monotone x' := fun i k hik ↦
    div_le_div_of_nonneg_right (sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hik)) (x 0))
      h1x0_pos.le
  have hupper' : ∀ i k : Fin m, i < k → IsSUpperActive x' X' i k := fun i k hik ↦
    isSUpperActive_iff.mpr ⟨hik, by
      dsimp [x', X']; rw [(isSUpperActive_iff.mp (hupper i.succ k.succ
        (Fin.succ_lt_succ_iff.mpr hik))).2]⟩
  let j' : Fin m := j.pred hj0
  have hj'_succ : j'.succ = j := Fin.succ_pred j hj0
  have hdiag' : ∀ i : Fin m, i ≠ j' → IsDiagActive x' X' i := fun i hij ↦ by
    have hi_ne : i.succ ≠ j := fun h ↦ hij (Fin.succ_injective _ (h.trans hj'_succ.symm))
    exact isDiagActive_iff.mpr (by dsimp [x', X']; rw [isDiagActive_iff.mp (hdiag i.succ hi_ne)])
  have hj'_lt : X' j' j' < x' j' := by
    dsimp [x', X']; rw [hj'_succ]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hj_lt (x 0)) h1x0_pos
  have hcp' := ih hfeas' hmono' hupper' hdiag' hj'_lt
  rw [hdecomp]
  exact (convex_cpBoxCone (m + 1)) (vecMulVec_mem_cpBoxCone he_cone)
    (padZeroTopLeft_mem_cpBoxCone hcp') (hx_box 0).1 h1x0_pos.le (by ring)

private lemma nearly_maximal_one_diag_last_eq_one {m : ℕ}
    (ih : ∀ {x' : Fin (m + 1) → ℝ} {X' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ},
      (x', X') ∈ qsmbSDPFeasible (m + 1) → Monotone x' →
      (∀ i k : Fin (m + 1), i < k → IsSUpperActive x' X' i k) →
      ∀ {j' : Fin (m + 1)}, (∀ i : Fin (m + 1), i ≠ j' → IsDiagActive x' X' i) →
      X' j' j' < x' j' → borderedMatrix x' X' ∈ cpBoxCone (m + 1))
    {x : Fin (m + 2) → ℝ} {X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible (m + 2)) (hmono : Monotone x)
    (hupper : ∀ i k : Fin (m + 2), i < k → IsSUpperActive x X i k)
    {j : Fin (m + 2)} (hj_last : j ≠ Fin.last (m + 1))
    (hdiag : ∀ i : Fin (m + 2), i ≠ j → IsDiagActive x X i) (hj_lt : X j j < x j)
    (hx_last : x (Fin.last (m + 1)) = 1) :
    borderedMatrix x X ∈ cpBoxCone (m + 2) := by
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hfeas.2.isHermitian
  let x' : Fin (m + 1) → ℝ := fun i ↦ x i.castSucc
  let X' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := X.submatrix Fin.castSucc Fin.castSucc
  have hfeas' : (x', X') ∈ qsmbSDPFeasible (m + 1) := by
    refine ⟨fun i k ↦ hfeas.1 i.castSucc k.castSucc, ?_⟩
    have hsub : borderedMatrix x' X' =
        (borderedMatrix x X).submatrix (Sum.map id Fin.castSucc) (Sum.map id Fin.castSucc) := by
      ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k <;> simp [x', X',
        Matrix.submatrix_apply]
    rw [hsub]; exact hfeas.2.submatrix (Sum.map id Fin.castSucc)
  have hmono' : Monotone x' := fun i k hik ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hik)
  have hupper' : ∀ i k : Fin (m + 1), i < k → IsSUpperActive x' X' i k := fun i k hik ↦
    isSUpperActive_iff.mpr ⟨hik, (isSUpperActive_iff.mp
      (hupper i.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hik))).2⟩
  let j' : Fin (m + 1) := j.castPred hj_last
  have hj'_cast : j'.castSucc = j := Fin.castSucc_castPred j hj_last
  have hdiag' : ∀ i : Fin (m + 1), i ≠ j' → IsDiagActive x' X' i := fun i hij ↦ by
    have hi_ne : i.castSucc ≠ j := fun h ↦ hij (Fin.castSucc_injective _ (h.trans hj'_cast.symm))
    exact isDiagActive_iff.mpr (by simpa [x',
      X'] using isDiagActive_iff.mp (hdiag i.castSucc hi_ne))
  have hj'_lt : X' j' j' < x' j' := by dsimp [x', X']; rw [hj'_cast]; exact hj_lt
  have hcp' := ih hfeas' hmono' hupper' hdiag' hj'_lt
  have hdup_eq : dupLastLinear m (borderedMatrix x' X') = borderedMatrix x X := by
    have hX_last_col : ∀ i : Fin (m + 1), X i.castSucc (Fin.last (m + 1)) = x i.castSucc :=
      fun i ↦ (isSUpperActive_iff.mp
        (hupper i.castSucc (Fin.last (m + 1)) (Fin.castSucc_lt_last i))).2
    have hX_last_row : ∀ i : Fin (m + 1), X (Fin.last (m + 1)) i.castSucc = x i.castSucc :=
      fun i ↦ by rw [hX_symm.apply i.castSucc (Fin.last (m + 1)), hX_last_col i]
    have hX_last_last : X (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
      rw [isDiagActive_iff.mp (hdiag (Fin.last (m + 1)) hj_last.symm), hx_last]
    ext a b
    rcases a with ⟨⟩ | k <;> rcases b with ⟨⟩ | l
    · simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply]
    · refine Fin.lastCases ?_ ?_ l <;>
        simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply, hx_last, x']
    · refine Fin.lastCases ?_ ?_ k <;>
        simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply, hx_last, x']
    · refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ ?_ l) k
      · refine Fin.lastCases ?_ ?_ l <;>
          simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply, hX_last_last, x', hX_last_row]
      · simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply, x', hX_last_col i]
      · intro p; simp [dupLastLinear, dupLastProj, Matrix.submatrix_apply, X']
  rw [← hdup_eq]
  exact dupLastLinear_mem_cpBoxCone hcp'

private lemma nearly_maximal_one_diag_j_zero_last_lt_one {m : ℕ}
    (ih : ∀ {x' : Fin (m + 1) → ℝ} {X' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ},
      (x', X') ∈ qsmbSDPFeasible (m + 1) → Monotone x' →
      (∀ i k : Fin (m + 1), i < k → IsSUpperActive x' X' i k) →
      ∀ {j' : Fin (m + 1)}, (∀ i : Fin (m + 1), i ≠ j' → IsDiagActive x' X' i) →
      X' j' j' < x' j' → borderedMatrix x' X' ∈ cpBoxCone (m + 1))
    {x : Fin (m + 2) → ℝ} {X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible (m + 2)) (hmono : Monotone x)
    (hupper : ∀ i k : Fin (m + 2), i < k → IsSUpperActive x X i k)
    (hdiag : ∀ i : Fin (m + 2), i ≠ 0 → IsDiagActive x X i) (hj_lt : X 0 0 < x 0)
    (hx_last_lt : x (Fin.last (m + 1)) < 1) :
    borderedMatrix x X ∈ cpBoxCone (m + 2) := by
  let lastIdx : Fin (m + 2) := Fin.last (m + 1)
  let α : ℝ := x lastIdx
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hx0_sq : x 0 ^ 2 ≤ X 0 0 := by
    have h := hschur.diag_nonneg (i := 0)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    nlinarith [sq (x 0)]
  have hx0_pos : 0 < x 0 := by nlinarith [sq_nonneg (x 0)]
  have hα_pos : 0 < α := lt_of_lt_of_le hx0_pos (hmono (Fin.zero_le lastIdx))
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hx_last_lt
  have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
  have hlast_ne0 : lastIdx ≠ 0 := by
    intro h; have : (lastIdx : ℕ) = 0 := congrArg Fin.val h; simp [lastIdx] at this
  have hX_last_col : ∀ i : Fin (m + 2), X i lastIdx = x i := fun i ↦ by
    by_cases hil : i = lastIdx
    · subst hil; exact isDiagActive_iff.mp (hdiag lastIdx hlast_ne0)
    · exact (isSUpperActive_iff.mp (hupper i lastIdx (Fin.lt_last_iff_ne_last.mpr hil))).2
  let Y : Matrix (Unit ⊕ Fin (m + 2)) (Unit ⊕ Fin (m + 2)) ℝ := borderedMatrix x X
  have hY_symm : Y.IsSymm := hfeas.2.isHermitian
  let v : Unit ⊕ Fin (m + 2) → ℝ := Pi.single (Sum.inl ()) 1
  let z : Unit ⊕ Fin (m + 2) → ℝ :=
    (1 / (1 - α)) • (Pi.single (Sum.inl ()) 1 - Pi.single (Sum.inr lastIdx) 1)
  have hv_cone : v ∈ homogUnitBoxCone (m + 2) :=
    mem_homogUnitBoxCone_iff.mpr ⟨by simp [v], fun i ↦ by simp [v]⟩
  have hYz : Y *ᵥ z = v := by
    ext a
    simp only [z, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mulVec_single_one]
    rcases a with ⟨⟩ | i
    · simp only [Y, borderedMatrix_apply₁₁, borderedMatrix_apply₁₂, v, Pi.single_apply, ite_true]
      change (1 / (1 - α)) * (1 - α) = 1; field_simp [h1α_ne]
    · simp only [Y, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂, hX_last_col i, sub_self,
        mul_zero, v, Pi.single_apply, reduceCtorEq, ite_false]
  have hzv : z ⬝ᵥ v = 1 / (1 - α) := by
    simp only [dotProduct, z, v, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, ite_true, reduceCtorEq,
      ite_false, sub_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  have hquad_pos : ∀ w : Unit ⊕ Fin (m + 2) → ℝ,
      0 ≤ w ⬝ᵥ (Y *ᵥ w) - (1 - α) * (w (Sum.inl ())) ^ 2 := by
    intro w
    let t : ℝ := (1 - α) * w (Sum.inl ())
    have hnn : 0 ≤ (w - t • z) ⬝ᵥ (Y *ᵥ (w - t • z)) := by
      simpa only [star_trivial] using hfeas.2.dotProduct_mulVec_nonneg (w - t • z)
    have hwz : w ⬝ᵥ (Y *ᵥ z) = w (Sum.inl ()) := by
      rw [hYz, dotProduct_comm]; exact single_one_dotProduct (Sum.inl ()) w
    have hzw : z ⬝ᵥ (Y *ᵥ w) = w (Sum.inl ()) := by
      calc z ⬝ᵥ (Y *ᵥ w) = (z ᵥ* Y) ⬝ᵥ w := Matrix.dotProduct_mulVec z Y w
        _ = (Yᵀ *ᵥ z) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
        _ = (Y *ᵥ z) ⬝ᵥ w := by rw [hY_symm.eq]
        _ = w ⬝ᵥ (Y *ᵥ z) := dotProduct_comm _ _
        _ = w (Sum.inl ()) := hwz
    have hzz : z ⬝ᵥ (Y *ᵥ z) = 1 / (1 - α) := by rw [hYz, hzv]
    have hexp : (w - t • z) ⬝ᵥ (Y *ᵥ (w - t • z)) =
        w ⬝ᵥ (Y *ᵥ w) - t * (w ⬝ᵥ (Y *ᵥ z)) - t * (z ⬝ᵥ (Y *ᵥ w)) +
          t ^ 2 * (z ⬝ᵥ (Y *ᵥ z)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hexp, hwz, hzw, hzz] at hnn
    have halg : w ⬝ᵥ (Y *ᵥ w) - t * w (Sum.inl ()) - t * w (Sum.inl ()) + t ^ 2 * (1 / (1 - α)) =
        w ⬝ᵥ (Y *ᵥ w) - (1 - α) * (w (Sum.inl ())) ^ 2 := by
      dsimp [t]; field_simp [h1α_ne]; ring
    linarith
  let x' : Fin (m + 2) → ℝ := fun i ↦ x i / α
  let X' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := (1 / α) • X
  have hX'_symm : X'.IsSymm := by
    ext i k; simp [X', (isSymm_borderedMatrix_iff.mp hY_symm).apply i k]
  have hdecomp : Y = (1 - α) • Matrix.vecMulVec v v + α • borderedMatrix x' X' := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k
    · simp [Y, v, Matrix.vecMulVec_apply]
    · simp only [Y, borderedMatrix_apply₁₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, v, Pi.single_apply, reduceCtorEq, ite_false,
        mul_zero, zero_add, x']; field_simp [hα_ne]
    · simp only [Y, borderedMatrix_apply₂₁, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, v, Pi.single_apply, reduceCtorEq, ite_false,
        zero_mul, x']; field_simp [hα_ne]; ring
    · simp only [Y, borderedMatrix_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, v, Pi.single_apply, reduceCtorEq, ite_false,
        mul_zero, zero_add, X']; field_simp [hα_ne]
  have hpsd' : (borderedMatrix x' X').PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_borderedMatrix_iff.mpr hX'_symm, fun w ↦ ?_⟩
    have hvv : w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (w (Sum.inl ())) ^ 2 := by
      rw [dotProduct_vecMulVec_self]; dsimp [v]; rw [single_one_dotProduct]
    have hsplit : w ⬝ᵥ (Y *ᵥ w) =
        (1 - α) * (w (Sum.inl ())) ^ 2 + α * (w ⬝ᵥ (borderedMatrix x' X' *ᵥ w)) := by
      conv_lhs => rw [hdecomp]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvv]
    have hq := hquad_pos w
    rw [hsplit] at hq; simp only [star_trivial]; nlinarith
  have hfeas' : (x', X') ∈ qsmbSDPFeasible (m + 2) := ⟨fun i k ↦ by
    simp only [x', X', Matrix.smul_apply, smul_eq_mul, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hfeas.1 i k) hα_pos.le, hpsd'⟩
  have hmono' : Monotone x' := fun i k hik ↦ div_le_div_of_nonneg_right (hmono hik) hα_pos.le
  have hupper' : ∀ i k : Fin (m + 2), i < k → IsSUpperActive x' X' i k := fun i k hik ↦
    isSUpperActive_iff.mpr ⟨hik, by
      simp only [x', X', Matrix.smul_apply, smul_eq_mul, one_div,
        (isSUpperActive_iff.mp (hupper i k hik)).2]; ring⟩
  have hdiag' : ∀ i : Fin (m + 2), i ≠ 0 → IsDiagActive x' X' i := fun i hi0 ↦
    isDiagActive_iff.mpr (by
      simp only [x', X', Matrix.smul_apply, smul_eq_mul, one_div,
        isDiagActive_iff.mp (hdiag i hi0)]; ring)
  have hj_lt' : X' 0 0 < x' 0 := by
    simp only [x', X', Matrix.smul_apply, smul_eq_mul, one_div, ← div_eq_inv_mul]
    exact div_lt_div_of_pos_right hj_lt hα_pos
  have hx'_last : x' lastIdx = 1 := div_self hα_ne
  have hcp' := nearly_maximal_one_diag_last_eq_one ih hfeas' hmono' hupper' hlast_ne0.symm
    hdiag' hj_lt' hx'_last
  change Y ∈ cpBoxCone (m + 2)
  rw [hdecomp]
  exact (convex_cpBoxCone (m + 2)) (vecMulVec_mem_cpBoxCone hv_cone) hcp'
    h1α_pos.le hα_pos.le (by ring)

/-- **Lemma `\label{lem:nearly_maximal_combined}` (part 2, `main1.tex:2317–2320`)**: When `(x, X)`
is SDP-feasible, `x` is sorted, all s-upper RLT inequalities are active, and all diagonal RLT
inequalities are active except for a single `X j j < x j`, `borderedMatrix x X ∈ cpBoxCone n`. -/
theorem nearly_maximal_one_diag_mem_cpBoxCone {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hfeas : (x, X) ∈ qsmbSDPFeasible n) (hmono : Monotone x)
    (hupper : ∀ i j : Fin n, i < j → IsSUpperActive x X i j) {j : Fin n}
    (hdiag : ∀ i : Fin n, i ≠ j → IsDiagActive x X i) (hj_lt : X j j < x j) :
    borderedMatrix x X ∈ cpBoxCone n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact Fin.elim0 j
    · obtain rfl := Fin.fin_one_eq_zero j
      exact nearly_maximal_one_diag_dim_one hfeas hj_lt
    · by_cases hj0 : j = 0
      · subst hj0
        have hx_last_le : x (Fin.last (m + 1)) ≤ 1 :=
          (mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas) (Fin.last (m + 1))).2
        rcases eq_or_lt_of_le hx_last_le with hx_last_eq | hx_last_lt
        · have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
            intro h; have : (0 : ℕ) = m + 1 := congrArg Fin.val h; omega
          exact nearly_maximal_one_diag_last_eq_one (ih (m + 1) (Nat.lt_succ_self (m + 1)))
            hfeas hmono hupper h0_ne_last hdiag hj_lt hx_last_eq
        · exact nearly_maximal_one_diag_j_zero_last_lt_one (ih (m + 1) (Nat.lt_succ_self (m + 1)))
            hfeas hmono hupper hdiag hj_lt hx_last_lt
      · exact nearly_maximal_one_diag_j_ne_zero (ih (m + 1) (Nat.lt_succ_self (m + 1)))
          hfeas hmono hupper hj0 hdiag hj_lt

end NearlyMaximalCP

section PropositionDiag

/-- **Proposition `\label{pro:diag}` (all-diagonal-active case, `main1.tex:651, 2383–2394`)**:
If an optimal SDP solution `(x, X)` satisfies `X i i = x i` for every `i`, then the SDP
relaxation is tight. -/
theorem qsmb_sdp_tight_of_all_diag_active {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hdiag : ∀ i : Fin n, IsDiagActive x X i) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  obtain ⟨σ, hmono, hfeas', _, _, _, hsub', _, hoptVal_eq, hsdpVal_eq, hopt_imp⟩ :=
    exists_sorted_perm_qsmbSDPFeasible hQ hsub c κ hopt.1
  let x' : Fin n → ℝ := x ∘ σ
  let X' : Matrix (Fin n) (Fin n) ℝ := X.submatrix σ σ
  have hmono' : Monotone x' := hmono
  have hopt' : IsQSMBSDPOptimal (Q.submatrix σ σ) (c ∘ σ) κ (x', X') := hopt_imp hopt
  let Xhat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ min (x' i) (x' j)
  have hXhat_symm : Xhat.IsSymm := by ext i j; simp [Xhat, min_comm]
  have hXhat_upper : ∀ i j : Fin n, i < j → IsSUpperActive x' Xhat i j := fun i j hij ↦
    isSUpperActive_iff.mpr ⟨hij, by simp [Xhat, min_eq_left (hmono' hij.le)]⟩
  have hXhat_diag : ∀ i : Fin n, IsDiagActive x' Xhat i := fun i ↦
    isDiagActive_iff.mpr (by simp [Xhat])
  have hcp : borderedMatrix x' Xhat ∈ cpBoxCone n :=
    nearly_maximal_all_diag_mem_cpBoxCone (qsmbSDPFeasible_mem_unitBox hfeas') hmono' hXhat_symm
      hXhat_upper hXhat_diag
  have hfeas_hat : (x', Xhat) ∈ qsmbSDPFeasible n :=
    borderedMatrix_mem_homogSDPSet_iff.mp (cpBoxCone_subset_homogSDPSet n hcp)
  have hX'_symm : X'.IsSymm := isSymm_borderedMatrix_iff.mp hfeas'.2.isHermitian
  have hX'_diag : ∀ i : Fin n, X' i i = Xhat i i := fun i ↦ by
    have hi := isDiagActive_iff.mp (hdiag (σ i)); simpa [X', x', Xhat] using hi
  have hX'_le : ∀ i j : Fin n, X' i j ≤ Xhat i j := fun i j ↦ by
    simp only [Xhat, Matrix.of_apply, le_min_iff]
    exact ⟨hfeas'.1 i j, by rw [hX'_symm.apply j i]; exact hfeas'.1 j i⟩
  have hobj_le : sdpObj (Q.submatrix σ σ) (c ∘ σ) κ (x', Xhat) ≤
      sdpObj (Q.submatrix σ σ) (c ∘ σ) κ (x', X') := by
    simp only [sdpObj_mk, frobInner_eq_sum]
    have hfrob_le : (∑ i : Fin n, ∑ j : Fin n, (Q.submatrix σ σ) i j * Xhat i j) ≤
        ∑ i : Fin n, ∑ j : Fin n, (Q.submatrix σ σ) i j * X' i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; rw [hX'_diag i]
        · exact mul_le_mul_of_nonpos_left (hX'_le i j) (hsub' i j hij)
    linarith
  have hopt_hat : IsQSMBSDPOptimal (Q.submatrix σ σ) (c ∘ σ) κ (x', Xhat) :=
    ⟨hfeas_hat, fun q hq ↦ le_trans hobj_le (hopt'.2 q hq)⟩
  rw [← hsdpVal_eq, ← hoptVal_eq]
  exact qsmb_sdp_tight_of_mem_cpBoxCone hopt_hat hcp

/-- **Proposition `\label{pro:diag}` (nearly maximal case, `main1.tex:652–653, 2393–2394`)**:
If a sorted optimal SDP solution `(x, X)` has all s-upper inequalities active and all diagonal
inequalities active except for a single `X j j < x j`, then the SDP relaxation is tight. -/
theorem qsmb_sdp_tight_of_nearly_maximal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (_hQ : Q.IsSymm) (_hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hmono : Monotone x)
    (hupper : ∀ i j : Fin n, i < j → IsSUpperActive x X i j) {j : Fin n}
    (hdiag : ∀ i : Fin n, i ≠ j → IsDiagActive x X i) (hj_lt : X j j < x j) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ :=
  qsmb_sdp_tight_of_mem_cpBoxCone hopt
    (nearly_maximal_one_diag_mem_cpBoxCone hopt.1 hmono hupper hdiag hj_lt)

/-- **Proposition `\label{pro:diag}` (sorted form, `main1.tex:647–656`)**: If a sorted optimal
SDP solution `(x, X)` satisfies either `∀ i, IsDiagActive x X i` or all s-upper inequalities
active with a single inactive diagonal `X j j < x j`, then the SDP relaxation is tight. -/
theorem qsmb_sdp_tight_of_diag_or_nearly_maximal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hmono : Monotone x)
    (hcase : (∀ i : Fin n, IsDiagActive x X i) ∨
      ((∀ i j : Fin n, i < j → IsSUpperActive x X i j) ∧
        ∃ j : Fin n, (∀ i : Fin n, i ≠ j → IsDiagActive x X i) ∧ X j j < x j)) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  rcases hcase with hdiag | ⟨hupper, j, hdiag, hj_lt⟩
  · exact qsmb_sdp_tight_of_all_diag_active hQ hsub c κ hopt hdiag
  · exact qsmb_sdp_tight_of_nearly_maximal hQ hsub c κ hopt hmono hupper hdiag hj_lt

/-- **Proposition `\label{pro:diag}` (`main1.tex:647–656`)**: Let `(x, X)` be an optimal solution
of the SDP relaxation. If after sorting by `x`, either `diag(X) = x` or all s-upper inequalities
are active and all diagonal inequalities are active except for a single `X j j < x j`, then the
SDP relaxation is tight. -/
theorem pro_diag {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X))
    (hsorted : ∃ σ : Equiv.Perm (Fin n),
      let x' := x ∘ σ
      let X' := X.submatrix σ σ
      Monotone x' ∧
      ((∀ i : Fin n, IsDiagActive x' X' i) ∨
        ((∀ i j : Fin n, i < j → IsSUpperActive x' X' i j) ∧
          ∃ j : Fin n, (∀ i : Fin n, i ≠ j → IsDiagActive x' X' i) ∧ X' j j < x' j))) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  obtain ⟨σ, hmono, hcase⟩ := hsorted
  have hopt' := isQSMBSDPOptimal_perm σ hopt
  rw [permAction_mk] at hopt'
  have htight := qsmb_sdp_tight_of_diag_or_nearly_maximal (isSymm_perm σ hQ)
    (isSubmodularMatrix_perm σ hsub) (c ∘ σ) κ hopt' hmono hcase
  rwa [qsmbSDPOptVal_perm, qsmbOptVal_perm] at htight

end PropositionDiag

section StrictlyLowerReduction

/-- **Lemma `\label{lem:lower_active_duplicate}` (`main1.tex:2404–2409`)**: If `(x, X)` is
SDP-feasible and sorted by `x`, and for `i < j` the s-lower inequality `X j i = x j` is active,
then the columns of `borderedMatrix x X` indexed by `Sum.inr i` and `Sum.inr j` are identical.
-/
theorem cols_eq_of_isSLowerActive {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible n) (hmono : Monotone x) {i j : Fin n} (hij : i < j)
    (hact : IsSLowerActive x X j i) :
    ∀ a : Unit ⊕ Fin n, borderedMatrix x X a (Sum.inr i) = borderedMatrix x X a (Sum.inr j) := by
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hfeas.2.isHermitian
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hfeas.2
  have hx_box : ∀ k, 0 ≤ x k ∧ x k ≤ 1 := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)
  have hact_eq : X j i = x j := (isSLowerActive_iff.mp hact).2
  have hx_eq : x i = x j := eq_of_isSLowerActive_of_monotone hX_symm hfeas.1 hmono hij hact
  have hXij_eq : X i j = x i := by rw [← hX_symm.apply i j, hact_eq, hx_eq]
  have hXji_eq : X j i = x i := by rw [hact_eq, hx_eq]
  have hXii_ge : x i ^ 2 ≤ X i i := by
    have h := hschur.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    nlinarith [sq (x i)]
  have hXjj_ge : x i ^ 2 ≤ X j j := by
    have h := hschur.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg, ← hx_eq] at h
    nlinarith [sq (x i)]
  have hXii_le : X i i ≤ x i := hfeas.1 i i
  have hXjj_le : X j j ≤ x i := hx_eq ▸ hfeas.1 j j
  have hdiag_eq : X i i = x i ∧ X j j = x i := by
    rcases eq_or_lt_of_le (hx_box i).1 with h0 | hpos
    · rw [← h0] at hXii_ge hXjj_ge hXii_le hXjj_le ⊢; exact ⟨by linarith, by linarith⟩
    · let u : Unit ⊕ Fin n → ℝ :=
        X j j • Pi.single (Sum.inr i) 1 - x i • Pi.single (Sum.inr j) 1
      have hquad : 0 ≤ u ⬝ᵥ (borderedMatrix x X *ᵥ u) := by
        simpa only [star_trivial] using hfeas.2.dotProduct_mulVec_nonneg u
      have hu_eval : u ⬝ᵥ (borderedMatrix x X *ᵥ u) = X j j * (X i i * X j j - x i ^ 2) := by
        dsimp [u]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, single_one_dotProduct, mulVec_single_one,
          borderedMatrix_apply₂₂, hXij_eq, hXji_eq]
        ring
      rw [hu_eval] at hquad
      have hdet : 0 ≤ X i i * X j j - x i ^ 2 :=
        nonneg_of_mul_nonneg_right hquad (lt_of_lt_of_le (sq_pos_of_pos hpos) hXjj_ge)
      exact ⟨by nlinarith, by nlinarith⟩
  let v : Unit ⊕ Fin n → ℝ := Pi.single (Sum.inr i) 1 - Pi.single (Sum.inr j) 1
  have hquad0 : v ⬝ᵥ (borderedMatrix x X *ᵥ v) = 0 := by
    dsimp [v]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, single_one_dotProduct,
      mulVec_single_one, borderedMatrix_apply₂₂, hdiag_eq.1, hdiag_eq.2, hXij_eq, hXji_eq]
    ring
  have hv_zero := mulVec_eq_zero_of_quadForm_eq_zero_fintype hfeas.2 hquad0
  intro a
  have ha := congrFun hv_zero a
  dsimp [v] at ha
  simp only [Matrix.mulVec_sub, Pi.sub_apply, mulVec_single_one] at ha
  exact sub_eq_zero.mp ha

private lemma sdpObj_factor_map {n : ℕ} (ι : Fin (n + 1) → Fin n)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : Fin (n + 1) → ℝ) (κ : ℝ)
    {w : Fin (n + 1) → ℝ} {what : Fin n → ℝ}
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {What : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ k : Fin (n + 1), w k = what (ι k))
    (hW : ∀ k l : Fin (n + 1), W k l = What (ι k) (ι l)) :
    let Qhat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), if ι k = a ∧ ι l = b then Q k l else 0
    let chat : Fin n → ℝ := fun a ↦ ∑ k : Fin (n + 1), if ι k = a then c k else 0
    sdpObj Q c κ (w, W) = sdpObj Qhat chat κ (what, What) := by
  intro Qhat chat
  simp only [sdpObj_mk, frobInner_eq_sum, dotProduct, Qhat, chat, Matrix.of_apply]
  have hlin : (∑ k : Fin (n + 1), c k * w k) =
      ∑ a : Fin n, (∑ k : Fin (n + 1), if ι k = a then c k else 0) * what a := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (∑ a : Fin n, (if ι k = a then c k else 0) * what a) =
        ∑ a : Fin n, if a = ι k then c k * what (ι k) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : a = ι k <;> simp [ha, Ne.symm]
    rw [heq, Finset.sum_ite_eq']; simp [hw k]
  have hquad : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), Q k l * W k l) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          if ι k = a ∧ ι l = b then Q k l else 0) * What a b := by
    simp_rw [Finset.sum_mul]
    have hpt : ∀ k l : Fin (n + 1),
        (∑ a : Fin n, ∑ b : Fin n,
          (if ι k = a ∧ ι l = b then Q k l else 0) * What a b) = Q k l * W k l := by
      intro k l
      have heq : (∑ a : Fin n, ∑ b : Fin n,
          (if ι k = a ∧ ι l = b then Q k l else 0) * What a b) =
          ∑ a : Fin n, if a = ι k then Q k l * What (ι k) (ι l) else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : a = ι k
          · subst ha
            have hb : (∑ b : Fin n,
                (if ι k = ι k ∧ ι l = b then Q k l else 0) * What (ι k) b) =
                ∑ b : Fin n, if b = ι l then Q k l * What (ι k) (ι l) else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by by_cases hb' : b = ι l <;> simp [hb', Ne.symm]
            rw [hb, Finset.sum_ite_eq']; simp
          · simp [ha, Ne.symm]
      rw [heq, Finset.sum_ite_eq']; simp [hW k l]
    symm
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin (n + 1),
          (∑ l : Fin (n + 1), (if ι k = a ∧ ι l = b then Q k l else 0) * What a b)
        = ∑ a : Fin n, ∑ k : Fin (n + 1), ∑ b : Fin n, ∑ l : Fin (n + 1),
            (if ι k = a ∧ ι l = b then Q k l else 0) * What a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (n + 1), ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin (n + 1),
            (if ι k = a ∧ ι l = b then Q k l else 0) * What a b := Finset.sum_comm
      _ = ∑ k : Fin (n + 1), ∑ a : Fin n, ∑ l : Fin (n + 1), ∑ b : Fin n,
            (if ι k = a ∧ ι l = b then Q k l else 0) * What a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ a : Fin n, ∑ b : Fin n,
            (if ι k = a ∧ ι l = b then Q k l else 0) * What a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), Q k l * W k l := by
          simp_rw [hpt]
  rw [hlin, hquad]

/-- **Proposition `\label{pro:at_least_one_strictly_lower}` (`main1.tex:661–668, 2434–2469`)**:
Suppose the SDP relaxation is tight for all submodular instances in dimension `n`. If a sorted
optimal SDP solution `(x, X)` in dimension `n + 1` has at least one active s-lower inequality
`X j i = x j` (`i < j`), then merging coordinates `i` and `j` yields tightness in dimension
`n + 1`. -/
theorem qsmb_sdp_tight_of_exists_isSLowerActive {n : ℕ}
    (ih : ∀ {Q' : Matrix (Fin n) (Fin n) ℝ}, Q'.IsSymm → IsSubmodularMatrix Q' →
      ∀ (c' : Fin n → ℝ) (κ' : ℝ), qsmbSDPOptVal Q' c' κ' = qsmbOptVal Q' c' κ')
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin (n + 1) → ℝ) (κ : ℝ) {x : Fin (n + 1) → ℝ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hmono : Monotone x)
    (hlower : ∃ i j : Fin (n + 1), i < j ∧ IsSLowerActive x X j i) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  rw [hopt.qsmbSDPOptVal_eq]
  obtain ⟨i, j, hij, hact⟩ := hlower
  have hcol := cols_eq_of_isSLowerActive hopt.1 hmono hij hact
  have hX_symm : X.IsSymm := isSymm_borderedMatrix_iff.mp hopt.1.2.isHermitian
  have hx_eq : x i = x j := by simpa only [borderedMatrix_apply₁₂] using hcol (Sum.inl ())
  have hX_col : ∀ k : Fin (n + 1), X k i = X k j := fun k ↦ by
    simpa only [borderedMatrix_apply₂₂] using hcol (Sum.inr k)
  have hX_row : ∀ k : Fin (n + 1), X i k = X j k := fun k ↦ by
    rw [← hX_symm.apply i k, ← hX_symm.apply j k, hX_col k]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, j.succAbove i₀ = i := by
    rw [← Set.mem_range, Fin.range_succAbove]; exact Set.mem_compl_singleton_iff.mpr hij.ne
  let ι : Fin (n + 1) → Fin n := Fin.insertNth (α := fun _ ↦ Fin n) j i₀ id
  have hι_j : ι j = i₀ := Fin.insertNth_apply_same (α := fun _ ↦ Fin n) j i₀ id
  have hι_succ : ∀ a : Fin n, ι (j.succAbove a) = a :=
    fun a ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n) j i₀ id a
  let Qhat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), if ι k = a ∧ ι l = b then Q k l else 0
  let chat : Fin n → ℝ := fun a ↦ ∑ k : Fin (n + 1), if ι k = a then c k else 0
  have hQhat_symm : Qhat.IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Qhat, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : ι k = a ∧ ι l = b
    · simp [h1, hQ.apply k l]
    · have h2 : ¬ (ι l = b ∧ ι k = a) := fun h ↦ h1 ⟨h.2, h.1⟩; simp [h1, h2]
  have hQhat_sub : IsSubmodularMatrix Qhat := fun a b hab ↦ by
    simp only [Qhat, Matrix.of_apply]
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
    split_ifs with hkl
    · exact hsub k l (fun h ↦ hab (by subst h; exact hkl.1.symm.trans hkl.2))
    · exact le_rfl
  let xhat : Fin n → ℝ := fun a ↦ x (j.succAbove a)
  let Xhat : Matrix (Fin n) (Fin n) ℝ := X.submatrix j.succAbove j.succAbove
  have hx_lift : ∀ k : Fin (n + 1), x k = xhat (ι k) := fun k ↦
    Fin.succAboveCases j (by rw [hι_j]; dsimp [xhat]; rw [hi₀, hx_eq]) (fun a ↦ by rw [hι_succ]) k
  have hX_lift : ∀ k l : Fin (n + 1), X k l = Xhat (ι k) (ι l) := fun k l ↦ by
    refine Fin.succAboveCases j ?_ ?_ k
    · rw [hι_j]
      refine Fin.succAboveCases j (by rw [hι_j, ← hX_row j, ← hX_col i, ← hi₀]; rfl)
        (fun b ↦ by rw [hι_succ, ← hX_row (j.succAbove b), ← hi₀]; rfl) l
    · intro a; rw [hι_succ]
      refine Fin.succAboveCases j (by rw [hι_j, ← hX_col (j.succAbove a), ← hi₀]; rfl)
        (fun b ↦ by rw [hι_succ]; rfl) l
  have hphat_feas : (xhat, Xhat) ∈ qsmbSDPFeasible n := by
    refine ⟨fun a b ↦ hopt.1.1 (j.succAbove a) (j.succAbove b), ?_⟩
    have hsubm : borderedMatrix xhat Xhat =
        (borderedMatrix x X).submatrix (Sum.map id j.succAbove) (Sum.map id j.succAbove) := by
      ext p q; rcases p with ⟨⟩ | a <;> rcases q with ⟨⟩ | b <;>
        simp [xhat, Xhat, Matrix.submatrix_apply]
    rw [hsubm]; exact hopt.1.2.submatrix (Sum.map id j.succAbove)
  have hsdp_eq := sdpObj_factor_map ι Q c κ hx_lift hX_lift
  obtain ⟨uhat, huhat_opt⟩ := exists_isQSMBOptimal Qhat chat κ
  have hle1 : quadFun Qhat chat κ uhat ≤ sdpObj Qhat chat κ (xhat, Xhat) := by
    rw [← huhat_opt.qsmbOptVal_eq, ← ih hQhat_symm hQhat_sub chat κ]
    exact csInf_le ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Qhat chat κ)).bddBelow
      ⟨(xhat, Xhat), hphat_feas, rfl⟩
  let uLift : Fin (n + 1) → ℝ := Fin.insertNth j (uhat i₀) uhat
  have huLift_eq : ∀ k : Fin (n + 1), uLift k = uhat (ι k) := fun k ↦
    Fin.succAboveCases j (by simp [uLift, hι_j]) (fun a ↦ by simp [uLift, hι_succ]) k
  have hquad_eq : quadFun Q c κ uLift = quadFun Qhat chat κ uhat := by
    rw [← sdpObj_vecMulVec, ← sdpObj_vecMulVec]
    exact sdpObj_factor_map ι Q c κ huLift_eq fun k l ↦ by
      simp only [Matrix.vecMulVec_apply, huLift_eq k, huLift_eq l]
  have huLift_mem : uLift ∈ unitBox (n + 1) :=
    mem_unitBox_iff.mpr fun k ↦ by rw [huLift_eq k]; exact mem_unitBox_iff.mp huhat_opt.1 (ι k)
  rw [← hquad_eq, ← hsdp_eq] at hle1
  exact le_trans (qsmbOptVal_le_of_mem Q c κ huLift_mem) hle1

end StrictlyLowerReduction

end Papers.arxiv_2504_03996
