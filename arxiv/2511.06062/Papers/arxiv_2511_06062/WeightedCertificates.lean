module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2511_06062.SDPDefs
public import Papers.arxiv_2511_06062.UniqueRecovery
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Weighted SOS Propagation Certificates and Reweighted SDP Tightness Witnesses

Weighted SOS certificates along GS propagation and square-propagation layers, plus `[3]×[4]×[3]`
unweighted and reweighted SDP tightness witnesses (`arXiv:2511.06062v1`).
## Main declarations
`entry_ne_zero_of_inGSProp`, `exists_weighted_sos_of_inGSProp`, `exists_weighted_sos_sPropLayer`,
`exists_weighted_sos_of_satisfiesGSProp`, `example4Mask`, `example10Tensor`, `example10Obs`,
`srPropSet_example4Mask`, `satisfiesSProp_example4Mask`, `isExactCompletion_example10Tensor`,
`eq_example10Tensor_of_isExactCompletion`, `algWeights_example4Mask`, `not_isTightSDPE_example10`,
`isTightWeightedSDPE_example11`.
## Source correspondence
Appendix A.4, Sec. 3, Sec. 4.2. None.
-/
public section
namespace Papers.arxiv_2511_06062
open MvPolynomial Matrix Optimization.SumOfSquares
open scoped BigOperators
/-! ### 1. Mode-pair equivalence, nonvanishing propagation, and SOS congruence helpers -/
section Certificates
variable {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
variable {T : TensorGrid n → ℝ}
private lemma max_eq_and_min_eq_iff {α : Type*} [LinearOrder α] {a b c e : α} :
    (max a b = max c e ∧ min a b = min c e) ↔ (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  refine ⟨fun ⟨hM, hm⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ rfl, h1 ▸ h2 ▸ rfl⟩)
    fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ max_comm _ _, h1 ▸ h2 ▸ min_comm _ _⟩⟩
  rcases le_total a b with h1 | h1 <;> rcases le_total c e with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at hm hM <;> tauto
private def ModePairEq (α₁ α₂ α₃ α₄ : TensorGrid n) : Prop :=
  ∀ k : Fin d, (α₁ k = α₃ k ∧ α₂ k = α₄ k) ∨ (α₁ k = α₄ k ∧ α₂ k = α₃ k)
private lemma modePairEq_of_isSquare {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄) :
    ModePairEq α₁ α₂ α₃ α₄ :=
  fun k ↦ max_eq_and_min_eq_iff.mp ⟨(isSquare_iff.mp hsq).2.1 k, (isSquare_iff.mp hsq).2.2 k⟩
private lemma modePairEq_swap {α₁ α₂ α₃ α₄ : TensorGrid n} (h : ModePairEq α₁ α₂ α₃ α₄) :
    ModePairEq α₄ α₃ α₁ α₂ := fun k ↦
  (h k).elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩
private lemma mul_eq_mul_of_modePairEq (hT : IsRankAtMostOneTensor T) {α₁ α₂ α₃ α₄ : TensorGrid n}
    (hm : ModePairEq α₁ α₂ α₃ α₄) : T α₁ * T α₂ = T α₃ * T α₄ := by
  obtain ⟨u, rfl⟩ := isRankAtMostOneTensor_iff.mp hT
  simp only [Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ (hm k).elim (fun ⟨h1, h2⟩ ↦ by simp [h1, h2])
    fun ⟨h1, h2⟩ ↦ by simp [h1, h2, mul_comm]
private lemma mul_sub_mul_mem_squareSubspaceJ2_of_modePairEq {α₁ α₂ α₃ α₄ : TensorGrid n}
    (hm : ModePairEq α₁ α₂ α₃ α₄) : X α₁ * X α₂ - X α₃ * X α₄ ∈ squareSubspaceJ2 n := by
  by_cases heq : (α₁ = α₃ ∧ α₂ = α₄) ∨ (α₁ = α₄ ∧ α₂ = α₃)
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · rw [mul_comm, sub_self]; exact zero_mem _
  · have mk : ∀ {a b c e : TensorGrid n}, ModePairEq a b c e → a = c → b = e :=
      fun hr h ↦ funext fun k ↦ (hr k).elim (·.2) fun u ↦ u.2.trans (h ▸ u.1)
    have sw : ∀ {a b c e : TensorGrid n}, ModePairEq a b c e → ModePairEq b a c e := fun hr k ↦
      (hr k).elim (fun u ↦ Or.inr ⟨u.2, u.1⟩) fun u ↦ Or.inl ⟨u.2, u.1⟩
    have h12 : α₁ ≠ α₂ := fun h ↦ heq (Or.inl ⟨funext fun k ↦ (hm k).elim (·.1) (h ▸ ·.2),
      funext fun k ↦ (hm k).elim (·.2) (h.symm ▸ ·.1)⟩)
    have h34 : α₃ ≠ α₄ := fun h ↦ heq (Or.inl ⟨funext fun k ↦ (hm k).elim (·.1) (h ▸ ·.1),
      funext fun k ↦ (hm k).elim (·.2) (h ▸ ·.2)⟩)
    exact mul_sub_mul_mem_squareSubspaceJ2 (isSquare_iff.mpr ⟨by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨h12, fun h ↦ heq (Or.inl ⟨h, mk hm h⟩),
          fun h ↦ heq (Or.inr ⟨h, mk (fun k ↦ (hm k).symm) h⟩)⟩,
        ⟨fun h ↦ heq (Or.inr ⟨mk (sw hm) h, h⟩),
          fun h ↦ heq (Or.inl ⟨mk (fun k ↦ (sw hm k).symm) h, h⟩)⟩, h34⟩,
      fun k ↦ (max_eq_and_min_eq_iff.mpr (hm k)).1, fun k ↦ (max_eq_and_min_eq_iff.mpr (hm k)).2⟩)
private lemma inGSProp_of_inSProp {β : TensorGrid n} (h : InSProp Ω β) : InGSProp Ω β := by
  have hb : ∀ x y : ZMod 2, (x + y + x + y = 0) ∧ (y + x + x + y = 0) := by decide
  induction h with
  | base hα => exact InGSProp.base hα
  | step hsq _ _ _ ih₁ ih₂ ih₃ =>
    refine InGSProp.step (isGeneralizedSquare_iff.mpr ⟨(isSquare_iff.mp hsq).1, funext fun c ↦
      ?_⟩) ih₁ ih₂ ih₃; simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply]
    exact (modePairEq_of_isSquare hsq c.1).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (hb _ _).1)
      fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (hb _ _).2
private lemma rankAtMostOne_of_exact (hE : IsExactCompletion Ω T_hat T) :
    IsRankAtMostOneTensor T :=
  isRankAtMostOneTensor_iff.mpr (isRankOneTensor_iff.mp (isExactCompletion_iff.mp hE).1).2
private lemma factor_ne_zero_of_inGSProp {u : (k : Fin d) → Fin (n k) → ℝ}
    (hMatch : ∀ α : Ω, Matrix.outerProd u α.1 = T_hat α) (hObs : ∀ α : Ω, T_hat α ≠ 0)
    {β : TensorGrid n} (hβ : InGSProp Ω β) : ∀ k : Fin d, u k (β k) ≠ 0 := by induction hβ with
  | @base α hα => exact fun k hk ↦ hObs ⟨α, hα⟩ (hMatch ⟨α, hα⟩ ▸
      (Matrix.outerProd_apply u α ▸ Finset.prod_eq_zero (Finset.mem_univ k) hk))
  | @step α₁ α₂ α₃ β hsq _ _ _ ih₁ ih₂ ih₃ =>
    intro k; have hsum := congrFun (isGeneralizedSquare_iff.mp hsq).2 ⟨k, β k⟩
    simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, ↓reduceIte] at hsum
    exact if h1 : α₁ k = β k then h1 ▸ ih₁ k else if h2 : α₂ k = β k then h2 ▸ ih₂ k else
      if h3 : α₃ k = β k then h3 ▸ ih₃ k else by simp [h1, h2, h3] at hsum
/-- Exact rank-one completions of nonzero observations are nonzero across $\mathcal{P}_{GS}$. -/
theorem entry_ne_zero_of_inGSProp (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) {β : TensorGrid n} (hβ : InGSProp Ω β) : T β ≠ 0 := by
  obtain ⟨_, u, rfl⟩ := isRankOneTensor_iff.mp (isExactCompletion_iff.mp hExact).1
  exact Matrix.outerProd_apply u β ▸ Finset.prod_ne_zero_iff.mpr
    fun k _ ↦ factor_ne_zero_of_inGSProp (isExactCompletion_iff.mp hExact).2 hObs hβ k
private lemma deg_C_fPoly (T : TensorGrid n → ℝ) (c : ℝ) (α : TensorGrid n) :
    (C c * fPoly T α).totalDegree ≤ 1 := by
  rw [← smul_eq_C_mul, show fPoly T α = X α + (-1 : ℝ) • C (T α) by
    simp [fPoly_def, sub_eq_add_neg]]
  exact (totalDegree_smul_le c _).trans ((totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_smul_le _ _).trans (by simp))))
private lemma sos3 (T : TensorGrid n → ℝ) (a b c : ℝ) (α β γ : TensorGrid n) :
    IsBoundedDegreeSOS 1 ((C a * fPoly T α + C b * fPoly T β + C c * fPoly T γ) ^ 2) :=
  isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le (deg_C_fPoly T a α) (deg_C_fPoly T b β))) (deg_C_fPoly T c γ)))
private lemma sos2 (T : TensorGrid n → ℝ) (a b : ℝ) (α β : TensorGrid n) :
    IsBoundedDegreeSOS 1 ((C a * fPoly T α + C b * fPoly T β) ^ 2) := by
  simpa using sos3 T a b 0 α β α
private def IsNonnegGSum (T : TensorGrid n → ℝ) (U : Set (TensorGrid n))
    (P : MvPolynomial (TensorGrid n) ℝ) : Prop := ∃ (S : Finset (TensorGrid n))
  (w : TensorGrid n → ℝ), (S : Set (TensorGrid n)) ⊆ U ∧ (∀ γ, 0 ≤ w γ) ∧
    P = ∑ γ ∈ S, C (w γ) * gPoly T γ
private lemma IsNonnegGSum.single {U : Set (TensorGrid n)} {α : TensorGrid n} (hα : α ∈ U)
    {c : ℝ} (hc : 0 ≤ c) : IsNonnegGSum T U (C c * gPoly T α) :=
  ⟨{α}, fun _ ↦ c, by simpa using hα, fun _ ↦ hc, by simp⟩
private lemma IsNonnegGSum.add {U : Set (TensorGrid n)} {P₁ P₂ : MvPolynomial (TensorGrid n) ℝ}
    (h₁ : IsNonnegGSum T U P₁) (h₂ : IsNonnegGSum T U P₂) : IsNonnegGSum T U (P₁ + P₂) := by
  classical obtain ⟨S₁, w₁, hU₁, hw₁, rfl⟩ := h₁; obtain ⟨S₂, w₂, hU₂, hw₂, rfl⟩ := h₂
  refine ⟨S₁ ∪ S₂, fun γ ↦ (if γ ∈ S₁ then w₁ γ else 0) + (if γ ∈ S₂ then w₂ γ else 0),
    Finset.coe_union S₁ S₂ ▸ Set.union_subset hU₁ hU₂, fun γ ↦ add_nonneg (by split_ifs <;>
    simp [hw₁]) (by split_ifs <;> simp [hw₂]), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ hγ ↦ by simp [hγ]),
    ← Finset.sum_subset Finset.subset_union_right (fun _ _ hγ ↦ by simp [hγ])]
  congr 1 <;> exact Finset.sum_congr rfl fun γ hγ ↦ by simp [hγ]
private def HasCertIn (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ) (T : TensorGrid n → ℝ)
    (U : Set (TensorGrid n)) (β : TensorGrid n) : Prop := ∀ c_β : ℝ, ∃ P p_tilde :
  MvPolynomial (TensorGrid n) ℝ, IsNonnegGSum T U P ∧ IsBoundedDegreeSOS 1 p_tilde ∧
    ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n) (-C (2 * c_β) * fPoly T β +
      p_tilde) (gPoly T β + P)
private lemma hasCertIn_of_mem_mask (hExact : IsExactCompletion Ω T_hat T)
    (U : Set (TensorGrid n)) {α : TensorGrid n} (hα : α ∈ Ω) : HasCertIn Ω T_hat T U α :=
  fun c_α ↦ ⟨0, 0, ⟨∅, 0, by simp, fun _ ↦ le_rfl, by simp⟩, isBoundedDegreeSOS_zero 1, by
    have hT := (isExactCompletion_iff.mp hExact).2 ⟨α, hα⟩
    rw [modEqSubspace_iff_sub_mem, show (gPoly T α + 0) - (-C (2 * c_α) * fPoly T α + 0) =
      gPoly T α + (2 * c_α) • fPoly T α by rw [smul_eq_C_mul]; ring]
    exact Submodule.mem_sup_left ((obsSubspaceI2 Ω T_hat).add_mem (gPoly_mem_obsSubspaceI2 hα hT)
      ((obsSubspaceI2 Ω T_hat).smul_mem _ (fPoly_mem_obsSubspaceI2 hα hT)))⟩
/-! ### 2. Weighted SOS propagation certificates along GS closures and S layers -/
private lemma gPoly_eq_fPoly (T : TensorGrid n → ℝ) (u : TensorGrid n) :
    gPoly T u = fPoly T u ^ 2 + C (2 * T u) * fPoly T u := by
  simp only [gPoly_def, fPoly_def, map_pow, map_mul, map_ofNat]; ring
private lemma mul_sub_mul_eq_fPoly {u v w z : TensorGrid n} (hT : T u * T v = T w * T z) :
    (X u * X v - X w * X z : MvPolynomial (TensorGrid n) ℝ) =
      (fPoly T u * fPoly T v + C (T v) * fPoly T u + C (T u) * fPoly T v) -
        (fPoly T w * fPoly T z + C (T z) * fPoly T w + C (T w) * fPoly T z) := by
  have hc : (C (T u) * C (T v) : MvPolynomial (TensorGrid n) ℝ) = C (T w) * C (T z) := by
    rw [← map_mul, ← map_mul, hT]
  simp only [fPoly_def]; linear_combination hc
private lemma C_mul_sub_mem_sup {u v w z : TensorGrid n} (c : ℝ) (hm : ModePairEq u v w z) :
    C c * (X u * X v - X w * X z) ∈ obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n := by
  rw [← smul_eq_C_mul]; exact Submodule.mem_sup_right
    ((squareSubspaceJ2 n).smul_mem c (mul_sub_mul_mem_squareSubspaceJ2_of_modePairEq hm))
private lemma absorb_fPoly {U : Set (TensorGrid n)} {α : TensorGrid n} (hα : α ∈ U)
    (hCert : HasCertIn Ω T_hat T U α) (c : ℝ) : ∃ Q p : MvPolynomial (TensorGrid n) ℝ,
      IsNonnegGSum T U Q ∧ IsBoundedDegreeSOS 1 p ∧
        (C (2 * c) * fPoly T α + Q) - p ∈ obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n := by
  obtain ⟨P, p, hP, hp, hmod⟩ := hCert c; rw [modEqSubspace_iff_sub_mem] at hmod
  refine ⟨C 1 * gPoly T α + P, p, (IsNonnegGSum.single hα zero_le_one).add hP, hp, ?_⟩
  rwa [show (C (2 * c) * fPoly T α + (C 1 * gPoly T α + P)) - p =
    (gPoly T α + P) - (-C (2 * c) * fPoly T α + p) by simp only [map_one, one_mul]; ring]
private lemma hasCertIn_of_modePairEq (hRank : IsRankAtMostOneTensor T) {U : Set (TensorGrid n)}
    {β α_i α_j α_k : TensorGrid n} (hm : ModePairEq β α_i α_j α_k) (hTi : T α_i ≠ 0)
    (hiU : α_i ∈ U) (hjU : α_j ∈ U) (hkU : α_k ∈ U) (hi : HasCertIn Ω T_hat T U α_i)
    (hj : HasCertIn Ω T_hat T U α_j) (hk : HasCertIn Ω T_hat T U α_k) :
    HasCertIn Ω T_hat T U β := fun c_β ↦ by
  let τ : ℝ := (T β + c_β) / T α_i; have hτ : τ * T α_i = T β + c_β := div_mul_cancel₀ _ hTi
  obtain ⟨Q_i, p_i, hQi, hpi, hmi⟩ := absorb_fPoly hiU hi (τ * c_β)
  obtain ⟨Q_j, p_j, hQj, hpj, hmj⟩ := absorb_fPoly hjU hj (T α_j + τ * T α_k)
  obtain ⟨Q_k, p_k, hQk, hpk, hmk⟩ := absorb_fPoly hkU hk (τ * (T α_j + τ * T α_k))
  let sqs := (C 1 * fPoly T β + C (-τ) * fPoly T α_i) ^ 2 +
    (C 1 * fPoly T α_j + C τ * fPoly T α_k) ^ 2
  let P_base := C (τ ^ 2) * gPoly T α_i + C 1 * gPoly T α_j + C (τ ^ 2) * gPoly T α_k
  refine ⟨P_base + Q_i + Q_j + Q_k, sqs + p_i + p_j + p_k, (IsNonnegGSum.single hiU
    (sq_nonneg τ)).add (IsNonnegGSum.single hjU zero_le_one) |>.add (IsNonnegGSum.single hkU
    (sq_nonneg τ)) |>.add hQi |>.add hQj |>.add hQk, (sos2 T 1 (-τ) β α_i).add (sos2 T 1 τ
    α_j α_k) |>.add hpi |>.add hpj |>.add hpk, modEqSubspace_iff_sub_mem.mpr ?_⟩
  have hid : (gPoly T β + P_base) - (-C (2 * c_β) * fPoly T β + sqs) =
      C (2 * (τ * c_β)) * fPoly T α_i + C (2 * (T α_j + τ * T α_k)) * fPoly T α_j +
        C (2 * (τ * (T α_j + τ * T α_k))) * fPoly T α_k +
        C (2 * τ) * (X β * X α_i - X α_j * X α_k) := by
    have hc : (C c_β : MvPolynomial (TensorGrid n) ℝ) = C τ * C (T α_i) - C (T β) := by
      simp [show c_β = τ * T α_i - T β by linarith]
    dsimp only [sqs, P_base]; simp_rw [gPoly_eq_fPoly]
    rw [mul_sub_mul_eq_fPoly (mul_eq_mul_of_modePairEq hRank hm)]
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat, hc]; ring
  rw [show (gPoly T β + (P_base + Q_i + Q_j + Q_k)) - (-C (2 * c_β) * fPoly T β + (sqs + p_i +
      p_j + p_k)) = ((C (2 * (τ * c_β)) * fPoly T α_i + Q_i - p_i) + (C (2 * (T α_j + τ * T α_k))
      * fPoly T α_j + Q_j - p_j) + (C (2 * (τ * (T α_j + τ * T α_k))) * fPoly T α_k + Q_k - p_k))
      + C (2 * τ) * (X β * X α_i - X α_j * X α_k) by linear_combination hid]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hmi hmj) hmk)
    (C_mul_sub_mem_sup _ hm)
private lemma gen_square_coord_cases {α₁ α₂ α₃ β : TensorGrid n}
    (hgs : IsGeneralizedSquare α₁ α₂ α₃ β) (q : Fin d) : (α₁ q = β q → α₂ q = α₃ q) ∧
      (α₁ q ≠ β q → (α₂ q = β q ∧ α₃ q = α₁ q) ∨ (α₂ q = α₁ q ∧ α₃ q = β q)) := by
  have hvec := (isGeneralizedSquare_iff.mp hgs).2
  have hz2 : ∀ x : ZMod 2, x + 1 + 0 + x ≠ 0 := by decide
  refine ⟨fun h1 ↦ by_contra fun h23 ↦ ?_, fun hne ↦ ?_⟩
  · have hv := congrFun hvec ⟨q, α₂ q⟩; simp only [Pi.add_apply, Pi.zero_apply,
      indicatorVecF2_apply, h1, Ne.symm h23, ↓reduceIte] at hv; exact hz2 _ hv
  · have hvβ := congrFun hvec ⟨q, β q⟩; have hvα := congrFun hvec ⟨q, α₁ q⟩
    simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, hne, Ne.symm hne,
      ↓reduceIte] at hvβ hvα
    by_cases h2β : α₂ q = β q
    · exact Or.inl ⟨h2β, by_contra fun h3α ↦ by
        have : α₂ q ≠ α₁ q := fun h ↦ hne (h.symm.trans h2β); simp [this, h3α] at hvα⟩
    · have h3β : α₃ q = β q := by_contra fun h3β ↦ by simp [h2β, h3β] at hvβ
      exact Or.inr ⟨by_contra fun h2α ↦ by
        have : α₃ q ≠ α₁ q := fun h ↦ hne (h.symm.trans h3β); simp [h2α, this] at hvα, h3β⟩
private lemma hasCertIn_univ_of_isGeneralizedSquare (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) {α₁ α₂ α₃ β : TensorGrid n}
    (hgs : IsGeneralizedSquare α₁ α₂ α₃ β) (hg₁ : InGSProp Ω α₁) (hg₂ : InGSProp Ω α₂)
    (hi : HasCertIn Ω T_hat T Set.univ α₁) (hj : HasCertIn Ω T_hat T Set.univ α₂)
    (hk : HasCertIn Ω T_hat T Set.univ α₃) : HasCertIn Ω T_hat T Set.univ β := fun c_β ↦ by
  let γ₁ : TensorGrid n := fun q ↦ if α₁ q ≠ β q then α₂ q else β q
  let γ₂ : TensorGrid n := fun q ↦ if α₁ q ≠ β q then α₃ q else β q
  let γ₃ : TensorGrid n := fun q ↦ if α₁ q ≠ β q then α₁ q else α₂ q
  have hm1 : ModePairEq β α₁ γ₁ γ₂ := fun q ↦ by
    dsimp only [γ₁, γ₂]; split_ifs with hq
    · exact ((gen_square_coord_cases hgs q).2 hq).elim (fun ⟨h2, h3⟩ ↦ Or.inl ⟨h2.symm, h3.symm⟩)
        fun ⟨h2, h3⟩ ↦ Or.inr ⟨h3.symm, h2.symm⟩
    · push Not at hq; exact Or.inl ⟨rfl, hq⟩
  have hm2 : ModePairEq γ₁ γ₃ α₁ α₂ := fun q ↦ by
    dsimp only [γ₁, γ₃]; split_ifs with hq <;>
      [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨(not_ne_iff.mp hq).symm, rfl⟩]
  have hm3 : ModePairEq γ₂ γ₃ α₁ α₃ := fun q ↦ by
    dsimp only [γ₂, γ₃]; split_ifs with hq
    · exact Or.inr ⟨rfl, rfl⟩
    · have hq' := not_ne_iff.mp hq; exact Or.inl ⟨hq'.symm, (gen_square_coord_cases hgs q).1 hq'⟩
  have hRank := rankAtMostOne_of_exact hExact
  have hT₁ := entry_ne_zero_of_inGSProp hExact hObs hg₁
  have hTγ₃ : T γ₃ ≠ 0 := by
    obtain ⟨hR1, hMatch⟩ := isExactCompletion_iff.mp hExact
    obtain ⟨_, u, rfl⟩ := isRankOneTensor_iff.mp hR1
    refine Matrix.outerProd_apply u γ₃ ▸ Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
    dsimp only [γ₃]; split_ifs <;> [exact factor_ne_zero_of_inGSProp hMatch hObs hg₁ q;
      exact factor_ne_zero_of_inGSProp hMatch hObs hg₂ q]
  let τ := (T β + c_β) / T α₁; let τ₃ := (T γ₁ + τ * T γ₂) / T γ₃
  have hτ : τ * T α₁ = T β + c_β := div_mul_cancel₀ _ hT₁
  have hτ₃ : τ₃ * T γ₃ = T γ₁ + τ * T γ₂ := div_mul_cancel₀ _ hTγ₃
  let c₁ := (2 * τ ^ 2 + 1) * T α₁ - τ * T β + τ₃ * T α₂ + τ * τ₃ * T α₃
  let c₂ := τ₃ ^ 2 * T α₂ + τ₃ * T α₁; let c₃ := τ₃ ^ 2 * T α₃ + τ * τ₃ * T α₁
  obtain ⟨Q_i, p_i, hQi, hpi, hmi⟩ := absorb_fPoly (Set.mem_univ α₁) hi c₁
  obtain ⟨Q_j, p_j, hQj, hpj, hmj⟩ := absorb_fPoly (Set.mem_univ α₂) hj c₂
  obtain ⟨Q_k, p_k, hQk, hpk, hmk⟩ := absorb_fPoly (Set.mem_univ α₃) hk c₃
  let P_base := C (2 * τ ^ 2 + 1) * gPoly T α₁ + C (τ₃ ^ 2) * gPoly T α₂ +
    C (τ₃ ^ 2) * gPoly T α₃ + C 1 * gPoly T γ₁ + C (τ ^ 2) * gPoly T γ₂ + C (τ₃ ^ 2) * gPoly T γ₃
  let sqs := (C 1 * fPoly T β + C (-τ) * fPoly T α₁) ^ 2 +
    (C 1 * fPoly T γ₁ + C τ * fPoly T γ₂ + C (-τ₃) * fPoly T γ₃) ^ 2 +
    (C 1 * fPoly T α₁ + C τ₃ * fPoly T α₂) ^ 2 + (C τ * fPoly T α₁ + C τ₃ * fPoly T α₃) ^ 2
  have hs : ∀ u {c : ℝ}, 0 ≤ c → IsNonnegGSum T Set.univ (C c * gPoly T u) :=
    fun u {_} hc ↦ IsNonnegGSum.single (Set.mem_univ u) hc
  refine ⟨P_base + Q_i + Q_j + Q_k, sqs + p_i + p_j + p_k, (hs α₁ (by positivity)).add
    (hs α₂ (sq_nonneg τ₃)) |>.add (hs α₃ (sq_nonneg τ₃)) |>.add (hs γ₁ zero_le_one) |>.add
    (hs γ₂ (sq_nonneg τ)) |>.add (hs γ₃ (sq_nonneg τ₃)) |>.add hQi |>.add hQj |>.add hQk,
    (sos2 T 1 (-τ) β α₁).add (sos3 T 1 τ (-τ₃) γ₁ γ₂ γ₃) |>.add (sos2 T 1 τ₃ α₁ α₂) |>.add
    (sos2 T τ τ₃ α₁ α₃) |>.add hpi |>.add hpj |>.add hpk, modEqSubspace_iff_sub_mem.mpr ?_⟩
  have hid : (gPoly T β + P_base) - (-C (2 * c_β) * fPoly T β + sqs) =
      C (2 * c₁) * fPoly T α₁ + C (2 * c₂) * fPoly T α₂ + C (2 * c₃) * fPoly T α₃ +
        (C (2 * τ) * (X β * X α₁ - X γ₁ * X γ₂) + C (2 * τ₃) * (X γ₁ * X γ₃ - X α₁ * X α₂) +
          C (2 * τ * τ₃) * (X γ₂ * X γ₃ - X α₁ * X α₃)) := by
    have hc : (C c_β : MvPolynomial (TensorGrid n) ℝ) = C τ * C (T α₁) - C (T β) := by
      simp [show c_β = τ * T α₁ - T β by linarith]
    have hγ₁ : (C (T γ₁) : MvPolynomial (TensorGrid n) ℝ) = C τ₃ * C (T γ₃) - C τ * C (T γ₂) := by
      simp [show T γ₁ = τ₃ * T γ₃ - τ * T γ₂ by linarith]
    dsimp only [sqs, P_base, c₁, c₂, c₃]; simp_rw [gPoly_eq_fPoly]
    rw [mul_sub_mul_eq_fPoly (mul_eq_mul_of_modePairEq hRank hm1),
      mul_sub_mul_eq_fPoly (mul_eq_mul_of_modePairEq hRank hm2),
      mul_sub_mul_eq_fPoly (mul_eq_mul_of_modePairEq hRank hm3)]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, hc, hγ₁]; ring
  rw [show (gPoly T β + (P_base + Q_i + Q_j + Q_k)) - (-C (2 * c_β) * fPoly T β + (sqs + p_i +
      p_j + p_k)) = ((C (2 * c₁) * fPoly T α₁ + Q_i - p_i) + (C (2 * c₂) * fPoly T α₂ + Q_j -
      p_j) + (C (2 * c₃) * fPoly T α₃ + Q_k - p_k)) + (C (2 * τ) * (X β * X α₁ - X γ₁ * X γ₂) +
      C (2 * τ₃) * (X γ₁ * X γ₃ - X α₁ * X α₂) + C (2 * τ * τ₃) * (X γ₂ * X γ₃ - X α₁ * X α₃)) by
      linear_combination hid]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hmi hmj) hmk)
    (Submodule.add_mem _ (Submodule.add_mem _ (C_mul_sub_mem_sup _ hm1)
      (C_mul_sub_mem_sup _ hm2)) (C_mul_sub_mem_sup _ hm3))
/-- Every grid index `β` in $\mathcal{P}_{GS}(\Omega)$ and scalar `c_β` admit a nonnegative
weighted diagonal SOS certificate modulo $I_2(\Omega, \hat{T}) + J_2$. -/
theorem exists_weighted_sos_of_inGSProp (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) {β : TensorGrid n} (hβ : InGSProp Ω β) (c_β : ℝ) :
    ∃ (S_β : Finset (TensorGrid n)) (w : TensorGrid n → ℝ) (p_tilde : MvPolynomial (TensorGrid n)
      ℝ), (∀ γ, 0 ≤ w γ) ∧ IsBoundedDegreeSOS 1 p_tilde ∧ ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔
      squareSubspaceJ2 n) (-C (2 * c_β) * fPoly T β + p_tilde) (gPoly T β + ∑ γ ∈ S_β, C (w γ) *
      gPoly T γ) := by
  have hcert : HasCertIn Ω T_hat T Set.univ β := by induction hβ with
    | base hα => exact hasCertIn_of_mem_mask hExact Set.univ hα
    | step hgs _ _ _ ih₁ ih₂ ih₃ =>
      exact hasCertIn_univ_of_isGeneralizedSquare hExact hObs hgs ‹_› ‹_› ih₁ ih₂ ih₃
  obtain ⟨_, p, ⟨S, w, _, hw, rfl⟩, hp, hmod⟩ := hcert c_β; exact ⟨S, w, p, hw, hp, hmod⟩
/-- Under generalized-square propagation on `Ω` and nowhere-zero observations `T_hat`, every grid
index `β` and scalar `c_β` admit a weighted degree-$\le 2$ sum-of-squares certificate. -/
theorem exists_weighted_sos_of_satisfiesGSProp (hGS : SatisfiesGSProp Ω)
    (hExact : IsExactCompletion Ω T_hat T) (hObs : ∀ α : Ω, T_hat α ≠ 0) (β : TensorGrid n)
    (c_β : ℝ) : ∃ (S_β : Finset (TensorGrid n)) (w : TensorGrid n → ℝ) (p_tilde : MvPolynomial
      (TensorGrid n) ℝ), (∀ γ, 0 ≤ w γ) ∧ IsBoundedDegreeSOS 1 p_tilde ∧ ModEqSubspace
      (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n) (-C (2 * c_β) * fPoly T β + p_tilde)
      (gPoly T β + ∑ γ ∈ S_β, C (w γ) * gPoly T γ) :=
  exists_weighted_sos_of_inGSProp hExact hObs (satisfiesGSProp_iff.mp hGS β) c_β
private lemma inSProp_of_mem_sPropCumul : ∀ {ℓ : ℕ} {β : TensorGrid n},
    β ∈ sPropCumul Ω ℓ → InSProp Ω β
  | 0, _, hβ => by rw [sPropCumul_zero, mem_srPropSet_iff] at hβ; induction hβ with
    | base hα => exact InSProp.base hα
    | step hsq hα₁ hα₂ _ ih => exact InSProp.step hsq (InSProp.base hα₁) ih (InSProp.base hα₂)
  | ℓ + 1, _, hβ => by
    rw [sPropCumul_succ] at hβ; exact hβ.elim inSProp_of_mem_sPropCumul fun ⟨_, _, _, h₁, h₂, h₃,
      hsq⟩ ↦ InSProp.step hsq (inSProp_of_mem_sPropCumul h₁) (inSProp_of_mem_sPropCumul h₂)
      (inSProp_of_mem_sPropCumul h₃)
private lemma hasCertIn_step_sPropCumul (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) {ℓ : ℕ} {α₁ α₂ α₃ β : TensorGrid n}
    (h₁ : α₁ ∈ sPropCumul Ω ℓ) (h₂ : α₂ ∈ sPropCumul Ω ℓ) (h₃ : α₃ ∈ sPropCumul Ω ℓ)
    (hsq : IsSquare α₁ α₂ α₃ β) (ih : ∀ {γ}, γ ∈ sPropCumul Ω ℓ → HasCertIn Ω T_hat T
      (sPropCumul Ω ℓ) γ) : HasCertIn Ω T_hat T (sPropCumul Ω ℓ) β :=
  hasCertIn_of_modePairEq (rankAtMostOne_of_exact hExact)
    (modePairEq_swap (modePairEq_of_isSquare hsq)) (entry_ne_zero_of_inGSProp hExact hObs
      (inGSProp_of_inSProp (inSProp_of_mem_sPropCumul h₃))) h₃ h₁ h₂ (ih h₃) (ih h₁) (ih h₂)
private lemma hasCertIn_sPropCumul (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) :
    ∀ (ℓ : ℕ) {α : TensorGrid n}, α ∈ sPropCumul Ω ℓ → HasCertIn Ω T_hat T (sPropCumul Ω ℓ) α
  | 0, _, hα => by
    rw [sPropCumul_zero] at hα ⊢; replace hα := mem_srPropSet_iff.mp hα; induction hα with
    | base h => exact hasCertIn_of_mem_mask hExact (srPropSet Ω) h
    | @step α₁ β α₂ _ hsq hα₁ hα₂ hβ ih =>
      have hm := fun {γ} (h : γ ∈ Ω) ↦ hasCertIn_of_mem_mask hExact (srPropSet Ω) h
      have inS := fun {γ} (h : InSRProp Ω γ) ↦ mem_srPropSet_iff.mpr h
      exact hasCertIn_of_modePairEq (rankAtMostOne_of_exact hExact)
        (modePairEq_swap (modePairEq_of_isSquare hsq))
        (entry_ne_zero_of_inGSProp hExact hObs (InGSProp.base hα₂))
        (inS (InSRProp.base hα₂)) (inS (InSRProp.base hα₁)) (inS hβ) (hm hα₂) (hm hα₁) ih
  | ℓ + 1, _, hβ => by
    rw [sPropCumul_succ] at hβ; have hmono : ∀ {γ}, HasCertIn Ω T_hat T (sPropCumul Ω ℓ) γ →
        HasCertIn Ω T_hat T (sPropCumul Ω (ℓ + 1)) γ := fun h c ↦ by
      obtain ⟨P, p, ⟨S, w, hSU, hw, hP⟩, hp, hm⟩ := h c
      exact ⟨P, p, ⟨S, w, hSU.trans (sPropCumul_mono Ω (Nat.le_succ ℓ)), hw, hP⟩, hp, hm⟩
    rcases hβ with hprev | ⟨α₁, α₂, α₃, h₁, h₂, h₃, hsq⟩
    · exact hmono (hasCertIn_sPropCumul hExact hObs ℓ hprev)
    · exact hmono (hasCertIn_step_sPropCumul hExact hObs h₁ h₂ h₃ hsq
        (hasCertIn_sPropCumul hExact hObs ℓ))
/-- Every `β` in layer $\mathcal{P}_{\ell+1}(\Omega) \setminus \mathcal{P}_\ell(\Omega)$
and `c_β : ℝ` admit a weighted SOS certificate supported in $\mathcal{P}_\ell(\Omega)$. -/
theorem exists_weighted_sos_sPropLayer (hExact : IsExactCompletion Ω T_hat T)
    (hObs : ∀ α : Ω, T_hat α ≠ 0) {ℓ : ℕ} {β : TensorGrid n}
    (hβ : β ∈ sPropLayer Ω (ℓ + 1)) (c_β : ℝ) : ∃ (S_β : Finset (TensorGrid n))
      (w : TensorGrid n → ℝ) (p_tilde : MvPolynomial (TensorGrid n) ℝ),
      (S_β : Set (TensorGrid n)) ⊆ sPropCumul Ω ℓ ∧ (∀ γ, 0 ≤ w γ) ∧ IsBoundedDegreeSOS 1
        p_tilde ∧ ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n) (-C (2 * c_β) *
        fPoly T β + p_tilde) (gPoly T β + ∑ γ ∈ S_β, C (w γ) * gPoly T γ) := by
  rw [sPropLayer_succ] at hβ; have hmem := hβ.1; rw [sPropCumul_succ] at hmem
  rcases hmem with hprev | ⟨α₁, α₂, α₃, h₁, h₂, h₃, hsq⟩
  · exact absurd hprev hβ.2
  · obtain ⟨_, p_tilde, ⟨S_β, w, hSU, hw, rfl⟩, hp, hmod⟩ :=
      hasCertIn_step_sPropCumul hExact hObs h₁ h₂ h₃ hsq (hasCertIn_sPropCumul hExact hObs ℓ) c_β
    exact ⟨S_β, w, p_tilde, hSU, hw, hp, hmod⟩
end Certificates
/-! ### 3. Three-mode `[3] × [4] × [3]` propagation mask and exact completion -/
private abbrev G343 := TensorGrid ![3, 4, 3]
private abbrev I3 := Fin 3 × Fin 4 × Fin 3
private def mk3 (i : Fin 3) (j : Fin 4) (k : Fin 3) : G343 :=
  Fin.cons i (Fin.cons j (Fin.cons k fun x : Fin 0 ↦ x.elim0))
private def toI3 (α : G343) : I3 := (α 0, α 1, α 2)
private def ofI3 (p : I3) : G343 := mk3 p.1 p.2.1 p.2.2
private abbrev b0 : G343 := mk3 2 3 0
private lemma mk3_eta (α : G343) : mk3 (α 0) (α 1) (α 2) = α := by funext m; fin_cases m <;> rfl
private lemma mk3_eq_iff {i₁ i₂ : Fin 3} {j₁ j₂ : Fin 4} {k₁ k₂ : Fin 3} :
    mk3 i₁ j₁ k₁ = mk3 i₂ j₂ k₂ ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ h3 ▸ rfl⟩
private lemma mk3_eq_tensorTriple (i : Fin 3) (j : Fin 4) (k : Fin 3) :
    mk3 i j k = tensorTriple (n := ![3, 4, 3]) i j k := by
  funext m; fin_cases m <;> [exact (tensorTriple_zero (n := ![3, 4, 3]) i j k).symm;
    exact (tensorTriple_one (n := ![3, 4, 3]) i j k).symm;
    exact (tensorTriple_two (n := ![3, 4, 3]) i j k).symm]
private lemma eq_ofI3_iff {α : G343} {p : I3} : α = ofI3 p ↔ toI3 α = p :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by rw [← h]; exact (mk3_eta α).symm⟩
private lemma toI3_inj {α β : G343} (h : toI3 α = toI3 β) : α = β :=
  (eq_ofI3_iff.mpr h).trans (mk3_eta β)
/-- Eight-element observation mask on `[3] × [4] × [3]` satisfying square propagation. -/
def example4Mask : Finset (TensorGrid ![3, 4, 3]) :=
  {mk3 0 0 0, mk3 0 1 1, mk3 1 0 1, mk3 1 1 1, mk3 2 2 1, mk3 2 0 2, mk3 2 2 2, mk3 1 3 2}
/-- Rank-one tensor $T = (1, 1, 10) \otimes (1, 1, 1, 10) \otimes (10, 1, 1)$ on `[3]×[4]×[3]`. -/
def example10Tensor : TensorGrid ![3, 4, 3] → ℝ := Matrix.outerProd
  (Fin.cons ![1, 1, 10] (Fin.cons ![1, 1, 1, 10] (Fin.cons ![10, 1, 1] fun x : Fin 0 ↦ x.elim0)))
/-- Outer-product definition of `example10Tensor`. -/
theorem example10Tensor_def : example10Tensor = Matrix.outerProd (Fin.cons ![1, 1, 10]
    (Fin.cons ![1, 1, 1, 10] (Fin.cons ![10, 1, 1] fun x : Fin 0 ↦ x.elim0))) := by rfl
/-- Restriction of `example10Tensor` to the observation mask `example4Mask`. -/
def example10Obs : example4Mask → ℝ := fun α ↦ example10Tensor α.1
/-- Evaluation of `example10Obs` at a masked entry. -/
@[simp] theorem example10Obs_apply (α : example4Mask) :
    example10Obs α = example10Tensor α.1 := by simp [example10Obs]
private def checkSq343 (α₁ α₂ α₃ α₄ : G343) : Bool :=
  decide ([α₁, α₂, α₃, α₄].Nodup ∧ (∀ k : Fin 3, max (α₁ k) (α₂ k) = max (α₃ k) (α₄ k)) ∧
    ∀ k : Fin 3, min (α₁ k) (α₂ k) = min (α₃ k) (α₄ k))
private def ex10Nat (α : G343) : ℕ := ![1, 1, 10] (α 0) * ![1, 1, 1, 10] (α 1) * ![10, 1, 1] (α 2)
private lemma example10Tensor_eq_nat (α : G343) : example10Tensor α = (ex10Nat α : ℝ) := by
  have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have h4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rw [example10Tensor_def, Matrix.outerProd_apply, Fin.prod_univ_three, ex10Nat]; push_cast
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> [rcases h3 (α 0) with h | h | h;
    rcases h4 (α 1) with h | h | h | h; rcases h3 (α 2) with h | h | h] <;>
    rw [h] <;> first | exact Nat.cast_one.symm | exact (by norm_num : (10 : ℝ) = ((10 : ℕ) : ℝ))
private lemma example10Tensor_b0 : example10Tensor b0 = 1000 := by
  rw [example10Tensor_eq_nat]; exact_mod_cast (by decide : ex10Nat b0 = 1000)
private lemma example10Tensor_pos (β : G343) : 0 < example10Tensor β := by
  rw [← mk3_eta β, example10Tensor_eq_nat]
  exact Nat.cast_pos.mpr ((by decide : ∀ i j k, 0 < ex10Nat (mk3 i j k)) _ _ _)
private lemma not_inSRProp_example4Mask_b0 : ¬ InSRProp example4Mask b0 := by
  have hno : ∀ α ∈ example4Mask, ∀ z ∈ example4Mask, α ≠ z →
      ¬ (∀ m : Fin 3, α m = z m ∨ α m = b0 m) := by decide
  suffices ∀ γ, InSRProp example4Mask γ → γ ≠ b0 from fun h ↦ this _ h rfl
  intro γ hγ; induction hγ with
  | @base α hα => revert α hα; decide
  | @step α₁ β α₂ γ hsq hα₁ hα₂ _ _ =>
    rintro rfl; have hnd := (isSquare_iff.mp hsq).1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact hno α₁ hα₁ α₂ hα₂ hnd.1.2.1 fun m ↦
      (modePairEq_of_isSquare hsq m).elim (fun ⟨h1, _⟩ ↦ Or.inl h1) fun ⟨h1, _⟩ ↦ Or.inr h1
private abbrev T12 := Fin 3 × Fin 4 × Fin 3 × Fin 3 × Fin 4 × Fin 3 × Fin 3 × Fin 4 × Fin 3 ×
  Fin 3 × Fin 4 × Fin 3
private def sr35ListRev : List T12 :=
  [(1,3,2,2,0,0,2,0,2,1,3,0),(2,2,2,2,0,0,2,0,2,2,2,0),(1,1,1,0,2,0,0,1,1,1,2,0),
   (1,1,1,2,0,0,1,0,1,2,1,0),(1,1,1,0,1,0,0,1,1,1,1,0),(0,0,0,2,1,1,0,1,1,2,0,0),
   (0,0,0,1,3,1,1,0,1,0,3,0),(0,1,1,1,3,2,1,1,1,0,3,2),(0,1,1,1,2,2,1,1,1,0,2,2),
   (2,2,2,1,0,2,2,0,2,1,2,2),(0,1,1,1,0,2,1,1,1,0,0,2),(2,2,1,2,3,2,2,2,2,2,3,1),
   (1,3,2,2,0,1,1,0,1,2,3,2),(0,1,1,1,3,1,1,1,1,0,3,1),(0,1,1,1,2,1,1,1,1,0,2,1),
   (1,1,1,2,0,1,1,0,1,2,1,1),(0,0,0,2,2,2,2,0,2,0,2,0),(1,1,1,2,0,2,1,0,1,2,1,2),
   (1,1,1,2,2,2,2,2,1,1,1,2),(0,1,1,2,2,2,2,2,1,0,1,2),(1,0,1,2,2,2,2,2,1,1,0,2),
   (1,0,1,2,2,2,2,0,2,1,2,1),(1,3,2,2,2,1,2,2,2,1,3,1),(2,2,1,2,0,2,2,2,2,2,0,1),
   (0,0,0,1,1,1,1,0,1,0,1,0),(0,0,0,1,1,1,0,1,1,1,0,0),(0,1,1,1,0,1,1,1,1,0,0,1)]
private def isMaskI3 : I3 → Bool | (0,0,0) | (0,1,1) | (1,0,1) | (1,1,1) | (2,2,1) |
  (2,0,2) | (2,2,2) | (1,3,2) => true | _ => false
private def sr35Step : List T12 → List I3
  | [] => [(0,0,0),(0,1,1),(1,0,1),(1,1,1),(2,2,1),(2,0,2),(2,2,2),(1,3,2)]
  | (a₁,a₂,a₃,d₁,d₂,d₃,b₁,b₂,b₃,g₁,g₂,g₃) :: L => let S := sr35Step L
    if isMaskI3 (a₁,a₂,a₃) && isMaskI3 (b₁,b₂,b₃) && ((d₁,d₂,d₃) ∈ S) &&
      checkSq343 (mk3 a₁ a₂ a₃) (mk3 d₁ d₂ d₃) (mk3 b₁ b₂ b₃) (mk3 g₁ g₂ g₃) then
      (g₁,g₂,g₃) :: S else S
private lemma inSRProp_of_mem_sr35 (p : I3) (hp : p ∈ sr35Step sr35ListRev) :
    InSRProp example4Mask (ofI3 p) := by
  have hm : ∀ q : I3, isMaskI3 q = true → ofI3 q ∈ example4Mask := by decide
  suffices ∀ L, ∀ q ∈ sr35Step L, InSRProp example4Mask (ofI3 q) from this _ p hp
  intro L; induction L with
  | nil => exact fun q hq ↦
      InSRProp.base (hm q ((by decide : ∀ q ∈ sr35Step [], isMaskI3 q = true) q hq))
  | cons t L ih =>
    rcases t with ⟨a₁,a₂,a₃,d₁,d₂,d₃,b₁,b₂,b₃,g₁,g₂,g₃⟩; intro q hq
    dsimp only [sr35Step] at hq; split_ifs at hq with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_cons.mp hq with rfl | h
      · exact InSRProp.step (isSquare_iff.mpr (of_decide_eq_true hc.2))
          (hm _ hc.1.1.1) (hm _ hc.1.1.2) (ih _ hc.1.2)
      · exact ih q h
    · exact ih q hq
private lemma inSRProp_example4Mask_of_ne {β : G343} (hβ : β ≠ b0) : InSRProp example4Mask β := by
  have hall : ∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 3,
      (i, j, k) = (2, 3, 0) ∨ (i, j, k) ∈ sr35Step sr35ListRev := by decide
  rw [← mk3_eta β]; rcases hall (β 0) (β 1) (β 2) with h | h
  · exact absurd (eq_ofI3_iff.mpr (by simpa [toI3] using h)) hβ
  · exact inSRProp_of_mem_sr35 _ h
/-- The SR closure $\mathcal{P}_{SR}(\Omega)$ of `example4Mask` omits only `(2, 3, 0)`. -/
theorem srPropSet_example4Mask : srPropSet example4Mask =
    ({tensorTriple (2 : Fin 3) (3 : Fin 4) (0 : Fin 3)} : Set (TensorGrid ![3, 4, 3]))ᶜ := by
  rw [← mk3_eq_tensorTriple]; ext β
  simp only [mem_srPropSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h heq ↦ by subst heq; exact not_inSRProp_example4Mask_b0 h,
    inSRProp_example4Mask_of_ne⟩
private lemma b0_mem_sPropCumul_one : b0 ∈ sPropCumul example4Mask 1 := by
  have hsq : IsSquare (mk3 1 3 1) (mk3 2 1 0) (mk3 1 1 1) b0 :=
    isSquare_iff.mpr (of_decide_eq_true (by decide))
  rw [sPropCumul_succ]; refine Or.inr ⟨mk3 1 3 1, mk3 2 1 0, mk3 1 1 1, ?_, ?_, ?_, hsq⟩ <;>
    (rw [sPropCumul_zero, mem_srPropSet_iff]; exact inSRProp_example4Mask_of_ne (by decide))
/-- The `[3] × [4] × [3]` mask `example4Mask` satisfies square propagation. -/
theorem satisfiesSProp_example4Mask : SatisfiesSProp example4Mask := by
  rw [satisfiesSProp_iff]; exact fun β ↦ if hβ : β = b0 then
    hβ ▸ inSProp_of_mem_sPropCumul b0_mem_sPropCumul_one else inSProp_of_mem_sPropCumul (ℓ := 0)
    (by rw [sPropCumul_zero, mem_srPropSet_iff]; exact inSRProp_example4Mask_of_ne hβ)
/-- `example10Tensor` is an exact rank-one completion of `example10Obs` on `example4Mask`. -/
theorem isExactCompletion_example10Tensor : IsExactCompletion example4Mask example10Obs
    example10Tensor := by
  rw [isExactCompletion_iff, isRankOneTensor_iff]; refine ⟨⟨fun h0 ↦ ?_, _, example10Tensor_def⟩,
    fun _ ↦ rfl⟩; have := example10Tensor_pos (mk3 0 0 0); simp [h0] at this
/-- Every exact rank-one completion of `example10Obs` on `example4Mask` is `example10Tensor`. -/
theorem eq_example10Tensor_of_isExactCompletion {T : TensorGrid ![3, 4, 3] → ℝ}
    (hExact : IsExactCompletion example4Mask example10Obs T) : T = example10Tensor := by
  have hRT := rankAtMostOne_of_exact hExact
  have hRE := rankAtMostOne_of_exact isExactCompletion_example10Tensor
  have hMatch := (isExactCompletion_iff.mp hExact).2; funext β
  induction satisfiesSProp_iff.mp satisfiesSProp_example4Mask β with
  | @base α hα => exact hMatch ⟨α, hα⟩
  | @step α₁ α₂ α₃ γ hsq _ _ _ ih₁ ih₂ ih₃ =>
    have hm := modePairEq_of_isSquare hsq; have h1 := mul_eq_mul_of_modePairEq hRT hm
    rw [ih₁, ih₂, ih₃] at h1; exact mul_left_cancel₀ (example10Tensor_pos α₃).ne'
      (h1.symm.trans (mul_eq_mul_of_modePairEq hRE hm))
/-- `algWeights example4Mask (1 / 100)` equals `1 / 100` at `(2, 3, 0)` and `1` elsewhere. -/
theorem algWeights_example4Mask : algWeights example4Mask (1 / 100 : ℝ) = fun β ↦
    if β = tensorTriple (2 : Fin 3) (3 : Fin 4) (0 : Fin 3) then (1 / 100 : ℝ) else 1 := by
  rw [← mk3_eq_tensorTriple]; funext β; rw [algWeights_apply]; by_cases hβ : β = b0
  · subst hβ; simp only [↓reduceIte]; have hidx : sPropLayerIdx example4Mask b0 = 1 := by
      rw [sPropLayerIdx_eq_iff_mem_sPropLayer ⟨1, b0_mem_sPropCumul_one⟩ 1, sPropLayer_succ]
      exact ⟨b0_mem_sPropCumul_one, fun h0 ↦ not_inSRProp_example4Mask_b0
        (mem_srPropSet_iff.mp (sPropCumul_zero example4Mask ▸ h0))⟩
    rw [hidx, pow_one]
  · simp only [hβ, ↓reduceIte, sPropLayerIdx_eq_zero_of_mem_srPropSet
      (mem_srPropSet_iff.mpr (inSRProp_example4Mask_of_ne hβ)), pow_zero]
/-! ### 4. Non-tightness of unweighted `(SDP-E)` and tightness of reweighted `(SDP-E^w)` -/
private lemma posSemidef_schur_lifted {σ : Type*} [Finite σ]
    {M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ} (hPSD : M.PosSemidef) (h00 : M (.inl ()) (.inl ()) = 1) :
    (lowerRightBlock M - Matrix.vecMulVec (fun β ↦ M (.inr β) (.inl ()))
      (fun β ↦ M (.inr β) (.inl ()))).PosSemidef := by
  have : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  set x : σ → ℝ := fun β ↦ M (.inr β) (.inl ())
  have hM : M = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit x)
      (Matrix.replicateRow Unit x)ᴴ (lowerRightBlock M) := by
    ext (⟨⟩ | α) (⟨⟩ | β) <;> [simpa using h00;
      simpa [x] using hPSD.isHermitian.apply (.inr β) (.inl ()); simp [x]; simp]
  have hprod : (Matrix.replicateRow Unit x)ᴴ * (1 : Matrix Unit Unit ℝ)⁻¹ *
      Matrix.replicateRow Unit x = Matrix.vecMulVec x x := by
    ext α β; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact hprod ▸ (Matrix.PosDef.one.fromBlocks₁₁ (Matrix.replicateRow Unit x)
    (lowerRightBlock M)).mp (hM ▸ hPSD)
private lemma apply_eq_zero_of_diag_eq_zero {σ : Type*} [Finite σ] {Z : Matrix σ σ ℝ}
    (hPSD : Z.PosSemidef) {p : σ} (hp : Z p p = 0) (q : σ) : Z p q = 0 := by
  cases nonempty_fintype σ; classical
  have hv : star (Pi.single p (1 : ℝ)) ⬝ᵥ Z *ᵥ Pi.single p 1 = 0 := by simpa [mulVec] using hp
  exact (by simpa using hPSD.isHermitian.apply q p : Z p q = Z q p).trans
    (by simpa [mulVec] using congrFun (hPSD.dotProduct_mulVec_zero_iff.mp hv) q)
private lemma two_mul_abs_le_diag_add_diag {σ : Type*} {Z : Matrix σ σ ℝ} (hPSD : Z.PosSemidef)
    (p q : σ) : 2 * |Z p q| ≤ Z p p + Z q q := by
  have hW := hPSD.submatrix ![p, q]
  have hsym : Z q p = Z p q := by simpa using hPSD.isHermitian.apply p q
  have h1 := hW.dotProduct_mulVec_nonneg ![1, 1]; have h2 := hW.dotProduct_mulVec_nonneg ![1, -1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at h1 h2
  rcases abs_cases (Z p q) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
private lemma srProp_eq_of_isFeasibleSDPE {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ} {T : TensorGrid n → ℝ}
    (hExact : IsExactCompletion Ω T_hat T) (hObs : ∀ α : Ω, T_hat α ≠ 0)
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hFeas : IsFeasibleSDPE Ω T_hat M)
    {β : TensorGrid n} (hβ : InSRProp Ω β) : M (.inr β) (.inl ()) = T β := by
  obtain ⟨hPSD, h00, hxΩ, hXΩ, hSq⟩ := isFeasibleSDPE_iff.mp hFeas
  have hMatch := (isExactCompletion_iff.mp hExact).2; have hRank := rankAtMostOne_of_exact hExact
  set x : TensorGrid n → ℝ := fun γ ↦ M (.inr γ) (.inl ())
  set Z := lowerRightBlock M - Matrix.vecMulVec x x
  have hZPSD : Z.PosSemidef := posSemidef_schur_lifted hPSD h00
  have hZΩ : ∀ α ∈ Ω, ∀ γ, M (.inr α) (.inr γ) = x α * x γ := fun α hα γ ↦ by
    have hdiag : Z α α = 0 := by simp [Z, vecMulVec_apply, x, hxΩ ⟨α, hα⟩, hXΩ ⟨α, hα⟩, sq]
    have h0 := apply_eq_zero_of_diag_eq_zero hZPSD hdiag γ
    simp only [Z, Matrix.sub_apply, lowerRightBlock_apply, vecMulVec_apply] at h0; linarith
  induction hβ with
  | @base α hα => exact (hxΩ ⟨α, hα⟩).trans (hMatch ⟨α, hα⟩).symm
  | @step α₁ δ α₂ γ hsq hα₁ hα₂ _ ih =>
    have hm := hSq α₁ δ α₂ γ hsq; rw [hZΩ α₁ hα₁ δ, hZΩ α₂ hα₂ γ] at hm; dsimp only [x] at hm
    rw [hxΩ ⟨α₁, hα₁⟩, hxΩ ⟨α₂, hα₂⟩, ← hMatch ⟨α₁, hα₁⟩, ← hMatch ⟨α₂, hα₂⟩, ih] at hm
    exact mul_left_cancel₀ ((hMatch ⟨α₂, hα₂⟩).symm ▸ hObs ⟨α₂, hα₂⟩)
      (hm.symm.trans (mul_eq_mul_of_modePairEq hRank (modePairEq_of_isSquare hsq)))
section Example10Witness
private abbrev T8 := ℕ × ℤ × Fin 3 × Fin 4 × Fin 3 × Fin 3 × Fin 4 × Fin 3
private noncomputable def listMat : List T8 → Matrix G343 G343 ℝ
  | [] => 0
  | (w, s, a₁, a₂, a₃, b₁, b₂, b₃) :: L =>
    let v : G343 → ℝ :=
      Pi.single (ofI3 (a₁, a₂, a₃)) 1 + (s : ℝ) • Pi.single (ofI3 (b₁, b₂, b₃)) 1
    (w : ℝ) • Matrix.vecMulVec v v + listMat L
private def listInt : List T8 → I3 → I3 → ℤ
  | [], _, _ => 0 | (w, s, a₁, a₂, a₃, b₁, b₂, b₃) :: L, p, q => (w : ℤ) *
    (((if p = (a₁, a₂, a₃) then 1 else 0) + s * if p = (b₁, b₂, b₃) then 1 else 0) *
     ((if q = (a₁, a₂, a₃) then 1 else 0) + s * if q = (b₁, b₂, b₃) then 1 else 0)) +
    listInt L p q
private lemma listMat_posSemidef : ∀ L, (listMat L).PosSemidef
  | [] => Matrix.PosSemidef.zero
  | _ :: L => ((Matrix.posSemidef_vecMulVec_self_star _).smul (Nat.cast_nonneg _)).add
      (listMat_posSemidef L)
private lemma listMat_apply : ∀ L (α β : G343), listMat L α β = (listInt L (toI3 α) (toI3 β) : ℝ)
  | [], _, _ => by simp [listMat, listInt]
  | (w, s, a₁, a₂, a₃, b₁, b₂, b₃) :: L, α, β => by
    simp only [listMat, listInt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, listMat_apply L,
      eq_ofI3_iff]; push_cast; rfl
private def ex10TermsI3 : List T8 :=
  [(10,-1,2,0,0,0,3,0),(1,1,0,0,1,2,3,0),(1,1,0,0,2,2,3,0),(10,1,0,1,0,2,3,0),(1,-1,2,1,1,0,3,0),
   (1,-1,0,3,1,2,1,0),(1,-1,0,1,0,2,3,1),(1,1,0,1,2,2,3,0),(10,1,0,2,0,2,3,0),(1,1,0,2,1,2,3,0),
   (1,1,0,2,2,2,3,0),(10,1,0,3,1,2,3,0),(10,1,0,3,2,2,3,0),(10,1,1,0,0,2,3,0),(1,-1,2,0,1,1,3,0),
   (1,-1,1,3,1,2,0,0),(1,-1,1,0,0,2,3,1),(1,1,1,0,2,2,3,0),(10,1,1,1,0,2,3,0),(1,-1,2,1,1,1,3,0),
   (1,-1,1,3,1,2,1,0),(1,-1,1,1,0,2,3,1),(1,1,1,1,2,2,3,0),(10,1,1,2,0,2,3,0),(1,1,1,2,1,2,3,0),
   (1,1,1,2,2,2,3,0),(10,1,1,3,1,2,3,0),(10,-1,2,3,2,1,3,0),(10,1,2,0,1,2,3,0),
   (10,-1,2,3,2,2,0,0),(10,1,2,1,1,2,3,0),(10,1,2,1,2,2,3,0),(10,-1,2,3,1,2,2,0),
   (10,-1,2,3,2,2,2,0)]
private def valI3 (p : I3) : ℤ :=
  (if p.1 == 2 then 10 else 1) * (if p.2.1 == 3 then 10 else 1) * (if p.2.2 == 0 then 10 else 1)
private def xI3 (p : I3) : ℤ := if p = (2, 3, 0) then 999 else valI3 p
private def loI3 (p q : I3) : I3 := (min p.1 q.1, min p.2.1 q.2.1, min p.2.2 q.2.2)
private def hiI3 (p q : I3) : I3 := (max p.1 q.1, max p.2.1 q.2.1, max p.2.2 q.2.2)
private def boxGe2 (l h : I3) : Bool := (l.1 != h.1 && l.2.1 != h.2.1) ||
  (l.1 != h.1 && l.2.2 != h.2.2) || (l.2.1 != h.2.1 && l.2.2 != h.2.2)
private def boxRHS (l h : I3) : ℤ := if h.1 == 2 && h.2.1 == 3 && l.2.2 == 0 then
    (if isMaskI3 (l.1, l.2.1, h.2.2) then 999 else 1000) * valI3 (l.1, l.2.1, h.2.2)
  else valI3 l * valI3 h
private lemma ex10_int_facts :
    (∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 3, (ex10Nat (mk3 i j k) : ℤ) = valI3 (i, j, k)) ∧
    (∑ i : Fin 3, ∑ j : Fin 4, ∑ k : Fin 3, listInt ex10TermsI3 (i, j, k) (i, j, k)) = 356 ∧
    (∀ i₁ : Fin 3, ∀ j₁ : Fin 4, ∀ k₁ : Fin 3, ∀ i₂ : Fin 3, ∀ j₂ : Fin 4, ∀ k₂ : Fin 3,
      let p : I3 := (i₁, j₁, k₁); let q : I3 := (i₂, j₂, k₂); p ≠ q →
      if boxGe2 (loI3 p q) (hiI3 p q) then
        xI3 p * xI3 q + listInt ex10TermsI3 p q = boxRHS (loI3 p q) (hiI3 p q)
      else (p = loI3 p q ∧ q = hiI3 p q) ∨ (p = hiI3 p q ∧ q = loI3 p q)) := by decide
/-- On `[3] × [4] × [3]` mask `example4Mask` with exact observations `example10Obs` from
`example10Tensor`, the unweighted semidefinite relaxation `(SDP-E)` is not tight. -/
theorem not_isTightSDPE_example10 : ¬ IsTightSDPE example4Mask example10Obs := by
  intro hTightSDP; obtain ⟨_, hExact', hTight⟩ := isTightSDPE_iff.mp hTightSDP
  obtain rfl := eq_example10Tensor_of_isExactCompletion hExact'
  obtain ⟨hVal, hTrZ, hBox⟩ := ex10_int_facts
  have hMask0 : ∀ α ∈ example4Mask, α ≠ b0 ∧ listInt ex10TermsI3 (toI3 α) (toI3 α) = 0 := by
    decide
  let x : G343 → ℝ := Function.update example10Tensor b0 999
  let Z₁ : Matrix G343 G343 ℝ := listMat ex10TermsI3
  let M := completedLiftMatrix x + Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 Z₁
  have hx_int : ∀ α, x α = (xI3 (toI3 α) : ℝ) := fun α ↦
    if hα : α = b0 then by subst hα; rfl else by
      have h230 : toI3 α ≠ (2, 3, 0) := fun h ↦ hα (eq_ofI3_iff.mpr h)
      simp only [x, Function.update_of_ne hα, xI3, h230, ↓reduceIte]
      rw [← mk3_eta α, example10Tensor_eq_nat]; exact_mod_cast hVal (α 0) (α 1) (α 2)
  have hZPSD : Z₁.PosSemidef := listMat_posSemidef ex10TermsI3
  have hFeas : IsFeasibleSDPE example4Mask example10Obs M := by
    refine isFeasibleSDPE_iff.mpr ⟨(completedLiftMatrix_def x ▸
        Matrix.posSemidef_vecMulVec_self_star (liftedVec x)).add
      (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.fromBlocks
        Matrix.isHermitian_zero rfl hZPSD.isHermitian) fun v ↦ by
          simpa [dotProduct, mulVec, Fintype.sum_sum_type] using
            hZPSD.dotProduct_mulVec_nonneg (fun α ↦ v (.inr α))),
      by simp [M], fun α ↦ by simp [M, x, (hMask0 α.1 α.2).1],
      fun α ↦ by simp [M, Z₁, x, (hMask0 α.1 α.2).1, listMat_apply, (hMask0 α.1 α.2).2, sq],
      fun α₁ α₂ α₃ α₄ hsq ↦ ?_⟩
    obtain ⟨hnd, hmax, hmin⟩ := isSquare_iff.mp hsq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    let p₁ := toI3 α₁; let p₂ := toI3 α₂; let p₃ := toI3 α₃; let p₄ := toI3 α₄
    have hc₁ := hBox p₁.1 p₁.2.1 p₁.2.2 p₂.1 p₂.2.1 p₂.2.2 (fun h ↦ hnd.1.1 (toI3_inj h))
    have hc₂ := hBox p₃.1 p₃.2.1 p₃.2.2 p₄.1 p₄.2.1 p₄.2.2 (fun h ↦ hnd.2.2.1 (toI3_inj h))
    change (if boxGe2 (loI3 p₁ p₂) (hiI3 p₁ p₂) then _ else _) at hc₁
    change (if boxGe2 (loI3 p₃ p₄) (hiI3 p₃ p₄) then _ else _) at hc₂
    rw [show loI3 p₁ p₂ = loI3 p₃ p₄ from Prod.ext (hmin 0) (Prod.ext (hmin 1) (hmin 2)),
      show hiI3 p₁ p₂ = hiI3 p₃ p₄ from Prod.ext (hmax 0) (Prod.ext (hmax 1) (hmax 2))] at hc₁
    by_cases hb : boxGe2 (loI3 p₃ p₄) (hiI3 p₃ p₄) = true
    · simp only [hb, ↓reduceIte] at hc₁ hc₂
      simp only [M, Z₁, Matrix.add_apply, completedLiftMatrix_apply, liftedVec_inr,
        Matrix.fromBlocks_apply₂₂, hx_int, listMat_apply]; exact_mod_cast hc₁.trans hc₂.symm
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc₁ hc₂
      rcases hc₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hc₂ with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        first | exact absurd (toI3_inj (h1.trans h2.symm)) hnd.1.2.1 |
          exact absurd (toI3_inj (h1.trans h3.symm)) hnd.1.2.2
  have htr_diff : (lowerRightBlock M).trace <
      (lowerRightBlock (completedLiftMatrix example10Tensor)).trace := by
    have htrZ : Z₁.trace = 356 := by
      simp only [Z₁, Matrix.trace, Matrix.diag_apply, listMat_apply]
      rw [← (⟨ofI3, toI3, fun _ ↦ rfl, mk3_eta⟩ : I3 ≃ G343).sum_comp]
      simp_rw [Fintype.sum_prod_type]; exact_mod_cast hTrZ
    have hsum : ∀ f : G343 → ℝ, (∑ β, f β) = f b0 + ∑ β ∈ Finset.univ.erase b0, f β :=
      fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ b0)).symm
    simp only [Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply, M, Z₁, Matrix.add_apply,
      completedLiftMatrix_apply, liftedVec_inr, Matrix.fromBlocks_apply₂₂] at htrZ ⊢
    rw [Finset.sum_add_distrib, htrZ, hsum fun β ↦ x β * x β,
      hsum fun β ↦ example10Tensor β * example10Tensor β, Finset.sum_congr rfl fun β hβ ↦
        show x β * x β = example10Tensor β * example10Tensor β by
          simp [x, Function.update_of_ne (Finset.ne_of_mem_erase hβ)]]
    simp only [x, Function.update_self, example10Tensor_b0]; linarith
  exact not_le_of_gt htr_diff
    ((isOptimalSDPE_iff.mp (((isTightSDPEAt_iff.mp hTight).1 _).mpr rfl)).2 M hFeas)
end Example10Witness
/-- Reweighted `(SDP-E^w)` with `algWeights example4Mask (1 / 100)` is tight on
`(example4Mask, example10Obs)` and uniquely recovers `completedLiftMatrix example10Tensor`. -/
theorem isTightWeightedSDPE_example11 :
    IsTightWeightedSDPE example4Mask example10Obs (algWeights example4Mask (1 / 100 : ℝ)) := by
  let w := algWeights example4Mask (1 / 100 : ℝ); have hw : ∀ β, w β = if β = b0 then
      (1 / 100 : ℝ) else 1 := fun β ↦ by
    dsimp only [w]; simpa [mk3_eq_tensorTriple] using congrFun algWeights_example4Mask β
  have hObs : ∀ α : example4Mask, example10Obs α ≠ 0 := fun α ↦ (example10Tensor_pos α.1).ne'
  have hFeasT :
      IsFeasibleSDPE example4Mask example10Obs (completedLiftMatrix example10Tensor) := by
    have hR := rankAtMostOne_of_exact isExactCompletion_example10Tensor
    refine isFeasibleSDPE_iff.mpr ⟨completedLiftMatrix_def _ ▸
      Matrix.posSemidef_vecMulVec_self_star _, by simp, fun α ↦ by simp, fun α ↦ by simp [sq],
      fun _ _ _ _ hsq ↦ by simpa using mul_eq_mul_of_modePairEq hR (modePairEq_of_isSquare hsq)⟩
  have hBound : ∀ M : Matrix (Unit ⊕ G343) (Unit ⊕ G343) ℝ, IsFeasibleSDPE example4Mask
      example10Obs M → weightedDiagObj w (completedLiftMatrix example10Tensor) ≤ weightedDiagObj w
      M ∧ (weightedDiagObj w M ≤ weightedDiagObj w (completedLiftMatrix example10Tensor) →
      M = completedLiftMatrix example10Tensor) := fun M hFeas ↦ by
    obtain ⟨hPSD, h00, hxΩ, hXΩ, hSq⟩ := isFeasibleSDPE_iff.mp hFeas
    set x : G343 → ℝ := fun β ↦ M (.inr β) (.inl ()); set Z := lowerRightBlock M - vecMulVec x x
    have hZPSD : Z.PosSemidef := posSemidef_schur_lifted hPSD h00
    have hZ_def : ∀ p q, Z p q = M (.inr p) (.inr q) - x p * x q := fun _ _ ↦ by
      simp [Z, vecMulVec_apply]
    have hx_ne : ∀ β ≠ b0, x β = example10Tensor β := fun β hne ↦
      srProp_eq_of_isFeasibleSDPE isExactCompletion_example10Tensor hObs hFeas
        (inSRProp_example4Mask_of_ne hne)
    let s : ℝ := 1000 - x b0; have hm : ∀ a p q : G343, (a ∈ example4Mask ∧ ex10Nat a = 10 ∧
        p ≠ b0 ∧ q ≠ b0 ∧ checkSq343 a b0 p q = true) → 2 * (10 * |s|) ≤ Z p p + Z q q := by
      rintro a p q ⟨ha, hNa, hp, hq, hsqB⟩
      have hTa : example10Tensor a = 10 := by rw [example10Tensor_eq_nat]; exact_mod_cast hNa
      have hsq := isSquare_iff.mpr (of_decide_eq_true hsqB)
      have hxa : x a = 10 := (hxΩ ⟨a, ha⟩).trans hTa
      have hZa0 : Z a b0 = 0 := apply_eq_zero_of_diag_eq_zero hZPSD
        (by rw [hZ_def, hXΩ ⟨a, ha⟩, example10Obs_apply, hTa, hxa]; ring) b0
      have h1 := hZ_def a b0; rw [hZa0, hxa, show x b0 = 1000 - s by ring] at h1
      have hmul := mul_eq_mul_of_modePairEq
        (rankAtMostOne_of_exact isExactCompletion_example10Tensor) (modePairEq_of_isSquare hsq)
      rw [hTa, example10Tensor_b0] at hmul
      have h2 := hZ_def p q; rw [hx_ne p hp, hx_ne q hq, show example10Tensor p *
        example10Tensor q = 10000 by linarith] at h2
      have h3 := two_mul_abs_le_diag_add_diag hZPSD p q
      rwa [show Z p q = -10 * s by linarith [hSq a b0 p q hsq], abs_mul,
        show |(-10 : ℝ)| = 10 by norm_num] at h3
    have hsum6 : (∑ β ∈ ({mk3 1 3 0, mk3 2 3 2, mk3 2 2 0, mk3 2 3 1, mk3 0 3 0, mk3 2 0 0} :
        Finset G343), Z β β) ≤ ∑ β ∈ Finset.univ.erase b0, Z β β :=
      Finset.sum_le_sum_of_subset_of_nonneg (by decide) fun _ _ _ ↦ hZPSD.diag_nonneg
    repeat rw [Finset.sum_insert (by simp [mk3_eq_iff])] at hsum6
    rw [Finset.sum_singleton] at hsum6
    have hm1 := hm (mk3 1 3 2) (mk3 1 3 0) (mk3 2 3 2) (by decide)
    have hm2 := hm (mk3 2 2 1) (mk3 2 2 0) (mk3 2 3 1) (by decide)
    have hm3 := hm (mk3 0 0 0) (mk3 0 3 0) (mk3 2 0 0) (by decide)
    have hobj_diff : weightedDiagObj w M -
        weightedDiagObj w (completedLiftMatrix example10Tensor) = (-20 * s + (1 / 100 : ℝ) *
          s ^ 2 + (1 / 100 : ℝ) * Z b0 b0) + ∑ β ∈ Finset.univ.erase b0, Z β β := by
      simp only [weightedDiagObj_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]; congr 1
      · rw [hw b0]; simp only [↓reduceIte, completedLiftMatrix_apply, liftedVec_inr,
          example10Tensor_b0]
        rw [show M (.inr b0) (.inr b0) = x b0 * x b0 + Z b0 b0 by linarith [hZ_def b0 b0],
          show x b0 = 1000 - s by ring]; ring
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_; have hne : β ≠ b0 := Finset.ne_of_mem_erase hβ
        rw [hw β]; simp only [hne, ↓reduceIte, one_mul, completedLiftMatrix_apply, liftedVec_inr]
        have h1 := hZ_def β β; rw [hx_ne β hne] at h1; linarith
    have hpos_ge : 0 ≤ (-20 * s + (1 / 100 : ℝ) * s ^ 2 + (1 / 100 : ℝ) * Z b0 b0) +
        ∑ β ∈ Finset.univ.erase b0, Z β β := by
      linarith [le_abs_self s, hZPSD.diag_nonneg (i := b0), sq_nonneg s, abs_nonneg s]
    refine ⟨sub_nonneg.mp (hobj_diff ▸ hpos_ge), fun hle ↦ ?_⟩
    have hs0 : s = 0 := abs_eq_zero.mp <| by
      linarith [le_abs_self s, hZPSD.diag_nonneg (i := b0), sq_nonneg s, abs_nonneg s]
    have hx_all : x = example10Tensor := funext fun β ↦
      if hβ : β = b0 then by subst hβ; linarith [hs0, example10Tensor_b0] else hx_ne β hβ
    have hZ_diag : ∀ β, Z β β = 0 := by
      have hs0' : -20 * s + (1 / 100 : ℝ) * s ^ 2 = 0 := by rw [hs0]; norm_num
      have hser : 0 ≤ ∑ β ∈ Finset.univ.erase b0, Z β β :=
        Finset.sum_nonneg fun _ _ ↦ hZPSD.diag_nonneg
      have hb0 : Z b0 b0 = 0 := by linarith [hZPSD.diag_nonneg (i := b0)]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hZPSD.diag_nonneg).mp
        (by linarith : ∑ β ∈ Finset.univ.erase b0, Z β β = 0)
      exact fun β ↦ if hβ : β = b0 then hβ ▸ hb0 else
        hall β (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩)
    ext (⟨⟩ | α) (⟨⟩ | β)
    · simpa using h00
    · rw [show M (.inl ()) (.inr β) = M (.inr β) (.inl ()) by
        simpa using hPSD.isHermitian.apply (.inr β) (.inl ())]; simpa [x] using congrFun hx_all β
    · simpa [x] using congrFun hx_all α
    · have h1 := hZ_def α β; rw [hx_all, apply_eq_zero_of_diag_eq_zero hZPSD (hZ_diag α) β] at h1
      simp only [completedLiftMatrix_apply, liftedVec_inr]; linarith
  rw [isTightWeightedSDPE_iff]; exact ⟨example10Tensor, isExactCompletion_example10Tensor,
    isTightWeightedSDPEAt_iff.mpr ⟨fun M ↦ ⟨fun hOpt ↦ (hBound M
      (isOptimalWeightedSDPE_iff.mp hOpt).1).2 ((isOptimalWeightedSDPE_iff.mp hOpt).2 _ hFeasT),
      fun hM ↦ hM ▸ isOptimalWeightedSDPE_iff.mpr ⟨hFeasT, fun M' hM' ↦ (hBound M' hM').1⟩⟩,
      le_antisymm (completedLiftMatrix_def _ ▸ Matrix.rank_vecMulVec_le _ _) <| by
        have hsub : (completedLiftMatrix example10Tensor).submatrix Sum.inl Sum.inl = 1 := by
          ext ⟨⟩ ⟨⟩; simp
        simpa [hsub] using
          Matrix.rank_submatrix_le (completedLiftMatrix example10Tensor) Sum.inl Sum.inl⟩⟩
end Papers.arxiv_2511_06062
