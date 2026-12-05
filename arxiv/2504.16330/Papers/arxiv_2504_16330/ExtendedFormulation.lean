module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import Papers.arxiv_2504_16330.SdpExactness
public import Papers.arxiv_2504_16330.OneSidedHull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Valid Inequalities and Copositive/SDP Liftings in the Extended Formulation

Formalizes extended matrix-lifting formulations, projection and intersection characterizations,
conic quadratic and copositive valid inequalities, exact SDP liftings, and one-sided/indicator
specializations (`arXiv:2504.16330v1`, Sections 1 and 5).

## Main declarations
* `iInf_epigraphHull_eq_iInf_twoSided`, `iInf_extendedHull_eq_iInf_twoSided`,
  `exists_mem_closure_convexHull_extendedSet_of_quad_constraints`, `mem_convexHull_epigraphSet_iff`,
  `mem_closure_convexHull_extendedSet_iff`, `connection_part_b_nonsymm_counterexample`.
* `mem_closure_convexHull_rankOneSet_of_mem_extendedSet`,
  `mem_closure_convexHull_rankOneSet_of_mem_closure_convexHull_extendedSet`,
  `valid_conic_quadratic_of_nonneg`, `valid_conic_quadratic_of_mem_extendedSet`,
  `posSemidef_and_forall_nonneg_rankOne_iff_copositive`,
  `posSemidef_and_forall_nonneg_mem_rankOneRelaxPos_iff_copositive`.
* `valid_submatrix_copositive_of_mem_extendedSet`, `validXSupport_without_psd_counterexample`,
  `valid_submatrix_copositive_of_mem_closure_convexHull_extendedSet`,
  `forall_nonneg_mem_closure_convexHull_rankOneSet_iff_submatrix_copositive`.
* `copositive_constraints_iff_sdp_system`, `valid_sdp_system_of_mem_extendedSet`,
  `copositive_constraints_iff_sdp_system_of_sub_vecMulVec`,
  `valid_sdp_system_of_mem_closure_convexHull_extendedSet`, `oneSided_submatrix_copositive_iff_sdp`,
  `valid_oneSided_conic_quadratic_of_nonneg`, `valid_oneSided_submatrix_copositive`,
  `valid_oneSided_submatrix_copositive_of_mem_closure_convexHull`, `valid_oneSided_submatrix_sdp`,
  `posSemidef_borderBlock_neg_iff`, `indicatorExtendedSet_submatrix_psd`,
  `indicatorExtendedSet_submatrix_psd_of_mem_closure_convexHull`.

## Source correspondence
`arXiv:2504.16330v1` (`main.tex`), Section 1 (`eq:formulationHull1`,
`eq:defBarX`, lines 145–163) and Section 5 (`prop:connection`, `cor:validGenForm`, `eq:validFixedD`,
`prop:validX`, `corr:validXSupport`, `propo:cop-sdp`, `prop:oneSidedExtended`, Remark 3,
lines 593–803; using `sdp_exactness` from `Papers.arxiv_2504_16330.SdpExactness`).

## Formalization Notes
* `prop:connection`(b) (line 597, `arXiv:2504.16330v1`) omits `X.IsSymm` on $\mathbb{R}^{2n + n^2}$
  (`mem_closure_convexHull_extendedSet_iff`, `connection_part_b_nonsymm_counterexample`); part (a)
  (line 596) makes standing $\bm{Q} \succeq \bm{0}$ explicit (`hQ : Q.PosSemidef`).
* `corr:validXSupport` (line 719, `arXiv:2504.16330v1`) leaves $\bm{X} \succeq \bm{x}\bm{x}^\top$
  (explicit in `prop:validX`, line 665) implicit in the equivalence with `eq:relaxPosOnly`
  (`forall_nonneg_mem_closure_convexHull_rankOneSet_iff_submatrix_copositive`,
  `validXSupport_without_psd_counterexample`).
-/

@[expose] public section

open Matrix Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_16330

/-! ### Private algebraic, Frobenius, and convex-closure helpers -/
private lemma vecMulVec_self_isSymm {n : Type*} (x : n → ℝ) : (Matrix.vecMulVec x x).IsSymm :=
  Matrix.ext fun _ _ ↦ mul_comm _ _
private lemma vecMulVec_self_posSemidef {n : Type*} [Finite n] (x : n → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star x
private lemma vecMulVec_neg_self {n : Type*} (x : n → ℝ) :
    Matrix.vecMulVec (-x) (-x) = Matrix.vecMulVec x x := by ext i j; simp [Matrix.vecMulVec_apply]
private lemma posSemidef_of_sub_vecMulVec {n : Type*} [Finite n] {x : n → ℝ} {X : Matrix n n ℝ}
    (hX : (X - Matrix.vecMulVec x x).PosSemidef) : X.PosSemidef := by
  simpa using hX.add (vecMulVec_self_posSemidef x)
private lemma isSymm_of_sub_vecMulVec {n : Type*} {x : n → ℝ} {X : Matrix n n ℝ}
    (hX : (X - Matrix.vecMulVec x x).PosSemidef) : X.IsSymm := by
  have heq : X = (X - Matrix.vecMulVec x x) + Matrix.vecMulVec x x := by abel
  exact heq ▸ (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).add (vecMulVec_self_isSymm x)
private lemma submatrix_sub_vecMulVec_posSemidef {n : Type*} {x : n → ℝ} {X : Matrix n n ℝ}
    (hX : (X - Matrix.vecMulVec x x).PosSemidef) (S : Finset n) :
    (X.submatrix (Subtype.val : {i : n // i ∈ S} → n) (Subtype.val : {i : n // i ∈ S} → n) -
      Matrix.vecMulVec (fun i : {i : n // i ∈ S} ↦ x i.1)
        (fun i : {i : n // i ∈ S} ↦ x i.1)).PosSemidef := by
  convert hX.submatrix (Subtype.val : {i : n // i ∈ S} → n) using 1; ext; simp [vecMulVec_apply]
private lemma frobenius_inner_vecMulVec_right {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (x : n → ℝ) : ⟪Q, Matrix.vecMulVec x x⟫_ℝ = dotProduct x (Q *ᵥ x) :=
  (real_inner_comm _ _).trans (frobenius_inner_vecMulVec_self x Q)
private lemma frobenius_inner_smul_right {n : Type*} [Fintype n] (Q X : Matrix n n ℝ) (r : ℝ) :
    ⟪Q, r • X⟫_ℝ = r * ⟪Q, X⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
private lemma dotProduct_mulVec_le_frobenius_inner {n : Type*} [Fintype n] {Q X : Matrix n n ℝ}
    {x : n → ℝ} (hQ : Q.PosSemidef) (hX : (X - Matrix.vecMulVec x x).PosSemidef) :
    dotProduct x (Q *ᵥ x) ≤ ⟪Q, X⟫_ℝ := by
  have hnn : 0 ≤ ⟪Q, X - Matrix.vecMulVec x x⟫_ℝ := frobenius_inner_nonneg_of_posSemidef hQ hX
  rw [inner_sub_right, frobenius_inner_vecMulVec_right] at hnn; linarith
private lemma dotProduct_sq_le_mulVec_of_sub_vecMulVec {n : Type*} [Fintype n] {x : n → ℝ}
    {X : Matrix n n ℝ} (hX : (X - Matrix.vecMulVec x x).PosSemidef) (d : n → ℝ) :
    (dotProduct d x) ^ 2 ≤ dotProduct d (X *ᵥ d) := by
  have hd := hX.dotProduct_mulVec_nonneg d
  have hvv : Matrix.vecMulVec x x *ᵥ d = (dotProduct x d) • x := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hvv, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x d, ← sq] at hd; linarith
private lemma posSupp_eq_suppFinset_of_nonneg {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) : posSupp d = suppFinset d := by
  ext i; simp only [mem_posSupp, mem_suppFinset]; exact ⟨ne_of_gt, fun h ↦ (hd i).lt_of_ne' h⟩
private lemma dotProduct_eq_submatrix_of_eq_zero {n : Type*} [Fintype n] (S : Finset n) {d : n → ℝ}
    (hd : ∀ i, i ∉ S → d i = 0) (x : n → ℝ) (X : Matrix n n ℝ) :
    dotProduct d x = dotProduct (fun i : {i : n // i ∈ S} ↦ d i.1)
        (fun i : {i : n // i ∈ S} ↦ x i.1) ∧
      dotProduct d (X *ᵥ d) = dotProduct (fun i : {i : n // i ∈ S} ↦ d i.1)
        (X.submatrix (Subtype.val : {i : n // i ∈ S} → n) (Subtype.val : {i : n // i ∈ S} → n) *ᵥ
          fun i : {i : n // i ∈ S} ↦ d i.1) := by
  have hsum : ∀ f : n → ℝ, (∀ i, i ∉ S → f i = 0) → (∑ i, f i) = ∑ i : {i : n // i ∈ S}, f i.1 :=
    fun f hf ↦ by rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ ↦ hf i),
      ← Finset.sum_coe_sort S f]
  refine ⟨hsum _ fun i hi ↦ by simp [hd i hi], ?_⟩
  rw [dotProduct, hsum _ fun i hi ↦ by simp [hd i hi]]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (d i.1 * ·) (hsum _ fun j hj ↦ by simp [hd j hj])
private lemma closure_convexHull_epigraph_linear_le {n : Type*} [Fintype n]
    {E : Set ((n → ℝ) × (n → ℝ) × ℝ)} (a c : n → ℝ) {r : ℝ}
    (hr : ∀ p ∈ E, r ≤ p.2.2 + dotProduct a p.1 + dotProduct c p.2.1) :
    ∀ p ∈ closure (convexHull ℝ E), r ≤ p.2.2 + dotProduct a p.1 + dotProduct c p.2.1 :=
  fun p hp ↦ closure_minimal (convexHull_min (fun q hq ↦ hr q hq)
    fun p₁ h₁ p₂ h₂ u v hu hv huv ↦ by
      have hlin : u * (p₁.2.2 + dotProduct a p₁.1 + dotProduct c p₁.2.1) +
          v * (p₂.2.2 + dotProduct a p₂.1 + dotProduct c p₂.2.1) =
          (u • p₁ + v • p₂).2.2 + dotProduct a (u • p₁ + v • p₂).1 +
            dotProduct c (u • p₁ + v • p₂).2.1 := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
          dotProduct_smul, smul_eq_mul]; ring
      calc r = u * r + v * r := by rw [← add_mul, huv, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)
        _ = _ := hlin)
    (isClosed_le continuous_const (by simp only [dotProduct]; fun_prop)) hp
private noncomputable def epigraphProjLinear {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    ((n → ℝ) × Matrix n n ℝ × (n → ℝ)) →ₗ[ℝ] ((n → ℝ) × (n → ℝ) × ℝ) :=
  ⟨⟨fun p ↦ (p.1, p.2.2, ⟪Q, p.2.1⟫_ℝ),
    fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (inner_add_right _ _ _))⟩,
    fun r p ↦ Prod.ext rfl (Prod.ext rfl (frobenius_inner_smul_right Q p.2.1 r))⟩
private lemma epigraphProjLinear_image_extendedSet_subset {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ⇑(epigraphProjLinear Q) '' extendedSet n ⊆ epigraphSet Q := by
  rintro _ ⟨⟨x, X, z⟩, hp, rfl⟩; rcases mem_extendedSet.mp hp with ⟨hz, hX, hsign⟩
  exact mem_epigraphSet.mpr ⟨hz, dotProduct_mulVec_le_frobenius_inner hQ hX, hsign⟩
private lemma epigraphProj_mem_closure_convexHull {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {G : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ))} {H : Set ((n → ℝ) × (n → ℝ) × ℝ)}
    (hGH : ⇑(epigraphProjLinear Q) '' G ⊆ H) {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ closure (convexHull ℝ G)) : (x, z, ⟪Q, X⟫_ℝ) ∈ closure (convexHull ℝ H) := by
  have hcont : Continuous (epigraphProjLinear Q) := Continuous.prodMk continuous_fst
    (Continuous.prodMk continuous_snd.snd
      (by change Continuous fun p : (n → ℝ) × Matrix n n ℝ × (n → ℝ) ↦ ⟪Q, p.2.1⟫_ℝ
          simp only [Matrix.frobenius_real_inner_eq_sum_mul]; fun_prop))
  exact closure_mono (convexHull_mono hGH) ((epigraphProjLinear Q).image_convexHull G ▸
    image_closure_subset_closure_image hcont ⟨(x, X, z), h, rfl⟩)
private lemma closure_convexHull_borderBlock_cone {n : Type*}
    (G : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ))) (S : Finset n)
    {P : Matrix (Unit ⊕ {i : n // i ∈ S}) (Unit ⊕ {i : n // i ∈ S}) ℝ → Prop}
    (hP_closed : IsClosed {B | P B})
    (hP_conv : ∀ {B₁ B₂} {u v : ℝ}, 0 ≤ u → 0 ≤ v → P B₁ → P B₂ → P (u • B₁ + v • B₂))
    (c₀ c₁ sgn : ℝ)
    (hG : ∀ p ∈ G, P (Matrix.borderBlock (c₀ + ∑ i ∈ S, c₁ * p.2.2 i)
      (fun i : {i : n // i ∈ S} ↦ sgn * p.1 i.1) (p.2.1.submatrix Subtype.val Subtype.val)))
    {x z : n → ℝ} {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ G)) :
    P (Matrix.borderBlock (c₀ + ∑ i ∈ S, c₁ * z i)
      (fun i : {i : n // i ∈ S} ↦ sgn * x i.1) (X.submatrix Subtype.val Subtype.val)) := by
  let Φ := fun p : (n → ℝ) × Matrix n n ℝ × (n → ℝ) ↦ Matrix.borderBlock
    (c₀ + ∑ i ∈ S, c₁ * p.2.2 i) (fun i : {i : n // i ∈ S} ↦ sgn * p.1 i.1)
    (p.2.1.submatrix Subtype.val Subtype.val)
  have hcont : Continuous Φ := continuous_pi fun c ↦ continuous_pi fun d ↦ by
    rcases c with _ | i <;> rcases d with _ | j <;> dsimp only [Φ, Matrix.borderBlock_inl_inl,
      Matrix.borderBlock_inl_inr, Matrix.borderBlock_inr_inl, Matrix.borderBlock_inr_inr,
      Matrix.submatrix_apply] <;> fun_prop
  have hconv : Convex ℝ {p | P (Φ p)} := fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ by
    have ha : c₀ + ∑ i ∈ S, c₁ * (u • p₁ + v • p₂).2.2 i =
        u * (c₀ + ∑ i ∈ S, c₁ * p₁.2.2 i) + v * (c₀ + ∑ i ∈ S, c₁ * p₂.2.2 i) := by
      have hc₀ : c₀ = (u + v) * c₀ := by rw [huv, one_mul]
      have hmul : ∀ (r : ℝ) (z' : n → ℝ), (∑ i ∈ S, c₁ * (r * z' i)) = r * ∑ i ∈ S, c₁ * z' i :=
        fun r z' ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, hmul]; linarith
    have hb : (fun i : {i : n // i ∈ S} ↦ sgn * (u • p₁ + v • p₂).1 i.1) =
        u • (fun i ↦ sgn * p₁.1 i.1) + v • (fun i ↦ sgn * p₂.1 i.1) := by ext i; simp; ring
    change P (Matrix.borderBlock _ _ (u • p₁.2.1.submatrix Subtype.val Subtype.val +
      v • p₂.2.1.submatrix Subtype.val Subtype.val))
    rw [ha, hb, Matrix.borderBlock_add, Matrix.borderBlock_smul, Matrix.borderBlock_smul]
    exact hP_conv hu hv hp₁ hp₂
  exact closure_minimal (convexHull_min (fun q hq ↦ hG q hq) hconv) (hP_closed.preimage hcont) h
private lemma submatrix_sub_vecMulVec_of_mem_closure_convexHull {n : Type*}
    (G : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ)))
    (hG : ∀ p ∈ G, (p.2.1 - Matrix.vecMulVec p.1 p.1).PosSemidef) (S : Finset n)
    {x z : n → ℝ} {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ G)) :
    (X.submatrix (Subtype.val : {i : n // i ∈ S} → n) (Subtype.val : {i : n // i ∈ S} → n) -
      Matrix.vecMulVec (fun i : {i : n // i ∈ S} ↦ x i.1)
        (fun i : {i : n // i ∈ S} ↦ x i.1)).PosSemidef := by
  rw [← Matrix.posSemidef_borderBlock_one_iff]
  simpa using closure_convexHull_borderBlock_cone G S isClosed_setOfPred_posSemidef
    (fun hu hv h₁ h₂ ↦ (h₁.smul hu).add (h₂.smul hv)) 1 0 1
    (fun p hp ↦ by simpa [Matrix.posSemidef_borderBlock_one_iff] using
      submatrix_sub_vecMulVec_posSemidef (hG p hp) S) h
private lemma posSemidef_sub_vecMulVec_of_mem_closure_convexHull {n : Type*} [Finite n]
    (G : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ)))
    (hG : ∀ p ∈ G, (p.2.1 - Matrix.vecMulVec p.1 p.1).PosSemidef)
    {x z : n → ℝ} {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ G)) :
    (X - Matrix.vecMulVec x x).PosSemidef := by
  let _ := Fintype.ofFinite n
  let f : n → {i : n // i ∈ (Finset.univ : Finset n)} := fun i ↦ ⟨i, Finset.mem_univ i⟩
  convert (submatrix_sub_vecMulVec_of_mem_closure_convexHull G hG Finset.univ h).submatrix f using 1
  ext i j; simp [f, Matrix.vecMulVec_apply]
private lemma flip_signIndicator {n : Type*} {x z : n → ℝ} (hz : IsBinary z)
    (hsign : SignIndicator x z) :
    IsBinary (fun i ↦ 1 - z i) ∧ OneSidedSignIndicator (-x) (fun i ↦ 1 - z i) :=
  ⟨fun i ↦ (hz i).elim (fun h0 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)),
    fun i ↦ by have h1 := (hsign i).1; simp only [Pi.neg_apply]; linarith⟩
private lemma le_iInf_epigraph_linear {n : Type*} [Fintype n] {E : Set ((n → ℝ) × (n → ℝ) × ℝ)}
    (a c : n → ℝ) {b : EReal}
    (hb : ∀ q ∈ E, b ≤ ((q.2.2 + dotProduct a q.1 + dotProduct c q.2.1 : ℝ) : EReal)) :
    b ≤ ⨅ p ∈ closure (convexHull ℝ E),
      ((p.2.2 + dotProduct a p.1 + dotProduct c p.2.1 : ℝ) : EReal) := le_iInf₂ fun p hp ↦ by
  induction b using EReal.rec with
  | bot => exact bot_le
  | top => rcases E.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
           · simp at hp
           · exact absurd (top_le_iff.mp (hb q hq)) (EReal.coe_ne_top _)
  | coe r => exact EReal.coe_le_coe_iff.mpr (closure_convexHull_epigraph_linear_le a c
      (fun q hq ↦ EReal.coe_le_coe_iff.mp (hb q hq)) p hp)

/-! ### Exactness of convex-hull relaxations and joint quadratic constraint lifting -/
/-- Exactness of minimizing `t + aᵀ x + cᵀ z` over `closure (convexHull ℝ (epigraphSet Q))`. -/
theorem iInf_epigraphHull_eq_iInf_twoSided {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (a c : n → ℝ) : (⨅ p ∈ closure (convexHull ℝ (epigraphSet Q)),
      ((p.2.2 + dotProduct a p.1 + dotProduct c p.2.1 : ℝ) : EReal)) =
      (⨅ p ∈ {p : (n → ℝ) × (n → ℝ) | IsBinary p.2 ∧ SignIndicator p.1 p.2},
        ((dotProduct p.1 (Q *ᵥ p.1) + dotProduct a p.1 + dotProduct c p.2 : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun ⟨x, z⟩ ⟨hz, hsign⟩ ↦ biInf_le _
    (subset_closure (subset_convexHull ℝ _ (mem_epigraphSet.mpr ⟨hz, le_rfl, hsign⟩))))
    (le_iInf_epigraph_linear a c fun ⟨x, z, t⟩ hq ↦ ?_)
  rcases mem_epigraphSet.mp hq with ⟨hz, hqt, hsign⟩
  have hmem : (x, z) ∈ {q : (n → ℝ) × (n → ℝ) | IsBinary q.2 ∧ SignIndicator q.1 q.2} := ⟨hz, hsign⟩
  exact (biInf_le _ hmem).trans (EReal.coe_le_coe_iff.mpr (by dsimp; linarith))
/-- Exactness of minimizing `⟪Q, X⟫_ℝ + aᵀ x + cᵀ z` over `closure (convexHull ℝ (extendedSet n))`
for `Q ⪰ 0`. -/
theorem iInf_extendedHull_eq_iInf_twoSided {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (a c : n → ℝ) : (⨅ p ∈ closure (convexHull ℝ (extendedSet n)),
      ((⟪Q, p.2.1⟫_ℝ + dotProduct a p.1 + dotProduct c p.2.2 : ℝ) : EReal)) =
      (⨅ p ∈ {p : (n → ℝ) × (n → ℝ) | IsBinary p.2 ∧ SignIndicator p.1 p.2},
        ((dotProduct p.1 (Q *ᵥ p.1) + dotProduct a p.1 + dotProduct c p.2 : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun ⟨x, z⟩ ⟨hz, hsign⟩ ↦ ?_) ?_
  · have hmem : (x, Matrix.vecMulVec x x, z) ∈ closure (convexHull ℝ (extendedSet n)) :=
      subset_closure (subset_convexHull ℝ _
        (mem_extendedSet.mpr ⟨hz, by simpa using Matrix.PosSemidef.zero, hsign⟩))
    exact (biInf_le _ hmem).trans (le_of_eq (by rw [frobenius_inner_vecMulVec_right]))
  · rw [← iInf_epigraphHull_eq_iInf_twoSided Q a c]
    exact le_iInf₂ fun ⟨x, X, z⟩ hp ↦ biInf_le _
      (epigraphProj_mem_closure_convexHull Q (epigraphProjLinear_image_extendedSet_subset hQ) hp)
/-- Joint quadratic constraint lifting via `X = x xᵀ` into the closed convex hull. -/
theorem exists_mem_closure_convexHull_extendedSet_of_quad_constraints {n m : Type*} [Fintype n]
    {x z : n → ℝ} {Q : m → Matrix n n ℝ} {a c : m → n → ℝ} {b : m → ℝ} (hz : IsBinary z)
    (hsign : SignIndicator x z)
    (hquad : ∀ j : m, dotProduct x (Q j *ᵥ x) + dotProduct (a j) x + dotProduct (c j) z ≤ b j) :
    ∃ X : Matrix n n ℝ, (x, X, z) ∈ closure (convexHull ℝ (extendedSet n)) ∧
      ∀ j : m, ⟪Q j, X⟫_ℝ + dotProduct (a j) x + dotProduct (c j) z ≤ b j :=
  ⟨Matrix.vecMulVec x x, subset_closure (subset_convexHull ℝ _
    (mem_extendedSet.mpr ⟨hz, by simpa using Matrix.PosSemidef.zero, hsign⟩)),
    fun j ↦ by rw [frobenius_inner_vecMulVec_right]; exact hquad j⟩

/-! ### Projection and intersection characterizations -/
/-- Projection characterization of `convexHull ℝ (epigraphSet Q)` for positive semidefinite `Q`. -/
theorem mem_convexHull_epigraphSet_iff {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {x z : n → ℝ} {t : ℝ} : (x, z, t) ∈ convexHull ℝ (epigraphSet Q) ↔
      ∃ X : Matrix n n ℝ, ⟪Q, X⟫_ℝ ≤ t ∧ (x, X, z) ∈ convexHull ℝ (extendedSet n) := by
  constructor
  · let K : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
      {p | ∃ X : Matrix n n ℝ, ⟪Q, X⟫_ℝ ≤ p.2.2 ∧ (p.1, X, p.2.1) ∈ convexHull ℝ (extendedSet n)}
    refine fun hp ↦ convexHull_min (t := K) (fun p hq ↦ ?_) ?_ hp
    · rcases p with ⟨x', z', t'⟩; rcases mem_epigraphSet.mp hq with ⟨hz, hqt, hsign⟩
      exact ⟨Matrix.vecMulVec x' x', by rwa [frobenius_inner_vecMulVec_right], subset_convexHull ℝ _
        (mem_extendedSet.mpr ⟨hz, by simpa using Matrix.PosSemidef.zero, hsign⟩)⟩
    · rintro ⟨x₁, z₁, t₁⟩ ⟨X₁, hle₁, hX₁⟩ ⟨x₂, z₂, t₂⟩ ⟨X₂, hle₂, hX₂⟩ a b ha hb hab
      refine ⟨a • X₁ + b • X₂, ?_, (convex_convexHull ℝ (extendedSet n)) hX₁ hX₂ ha hb hab⟩
      change ⟪Q, a • X₁ + b • X₂⟫_ℝ ≤ a * t₁ + b * t₂
      rw [inner_add_right, frobenius_inner_smul_right, frobenius_inner_smul_right]
      dsimp at hle₁ hle₂; nlinarith
  · rintro ⟨X, hle, hX⟩
    have hproj : (x, z, ⟪Q, X⟫_ℝ) ∈ convexHull ℝ (epigraphSet Q) := by
      have himg : epigraphProjLinear Q (x, X, z) ∈
          ⇑(epigraphProjLinear Q) '' convexHull ℝ (extendedSet n) := ⟨(x, X, z), hX, rfl⟩
      rw [(epigraphProjLinear Q).image_convexHull] at himg
      exact convexHull_mono (epigraphProjLinear_image_extendedSet_subset hQ) himg
    let U : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
      {p | (p.1, p.2.1, p.2.2 + (t - ⟪Q, X⟫_ℝ)) ∈ convexHull ℝ (epigraphSet Q)}
    have hU : (x, z, ⟪Q, X⟫_ℝ) ∈ U := convexHull_min (fun p hp ↦ by
      rcases p with ⟨x', z', t'⟩; rcases mem_epigraphSet.mp hp with ⟨hz, hqt, hsign⟩
      exact subset_convexHull ℝ _ (mem_epigraphSet.mpr ⟨hz, by linarith, hsign⟩))
      (fun p₁ h₁ p₂ h₂ u v hu hv huv ↦ by
        have hcomb := (convex_convexHull ℝ (epigraphSet Q)) h₁ h₂ hu hv huv
        have hpt : u • (p₁.1, p₁.2.1, p₁.2.2 + (t - ⟪Q, X⟫_ℝ)) +
            v • (p₂.1, p₂.2.1, p₂.2.2 + (t - ⟪Q, X⟫_ℝ)) =
            ((u • p₁ + v • p₂).1, (u • p₁ + v • p₂).2.1,
              (u • p₁ + v • p₂).2.2 + (t - ⟪Q, X⟫_ℝ)) := Prod.ext rfl (Prod.ext rfl (by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc u * (p₁.2.2 + (t - ⟪Q, X⟫_ℝ)) + v * (p₂.2.2 + (t - ⟪Q, X⟫_ℝ))
              = u * p₁.2.2 + v * p₂.2.2 + (u + v) * (t - ⟪Q, X⟫_ℝ) := by ring
            _ = u * p₁.2.2 + v * p₂.2.2 + (t - ⟪Q, X⟫_ℝ) := by rw [huv, one_mul]))
        change _ ∈ convexHull ℝ (epigraphSet Q); rwa [← hpt]) hproj
    simpa [U] using hU
/-- Symmetric intersection characterization of `closure (convexHull ℝ (extendedSet n))`. -/
theorem mem_closure_convexHull_extendedSet_iff {n : Type*} [Fintype n] {x z : n → ℝ}
    {X : Matrix n n ℝ} : (x, X, z) ∈ closure (convexHull ℝ (extendedSet n)) ↔
      X.IsSymm ∧ ∀ Q : Matrix n n ℝ, Q.PosSemidef →
        (x, z, ⟪Q, X⟫_ℝ) ∈ closure (convexHull ℝ (epigraphSet Q)) := by
  refine ⟨fun h ↦ ⟨isSymm_of_sub_vecMulVec (posSemidef_sub_vecMulVec_of_mem_closure_convexHull
    (extendedSet n) (fun _ hp ↦ (mem_extendedSet.mp hp).2.1) h), fun Q hQ ↦
    epigraphProj_mem_closure_convexHull Q (epigraphProjLinear_image_extendedSet_subset hQ) h⟩, ?_⟩
  rintro ⟨hXsym, hall⟩; by_contra hpcl
  classical
  let eMat : Matrix n n ℝ →ₗ[ℝ] (n → n → ℝ) := ⟨⟨fun M i j ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hpi : Continuous eMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  have heMat : IsInducing eMat :=
    (Homeomorph.mk ⟨eMat, Matrix.of, fun _ ↦ rfl, fun _ ↦ rfl⟩ hpi hpi).isInducing
  have : LocallyConvexSpace ℝ (Matrix n n ℝ) := heMat.locallyConvexSpace
  obtain ⟨f, u, hfu, hfS⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (extendedSet n)).closure isClosed_closure hpcl
  let a : n → ℝ := fun i ↦ f (Pi.single i 1, 0, 0); let c : n → ℝ := fun i ↦ f (0, 0, Pi.single i 1)
  let M : Matrix n n ℝ := Matrix.of fun i j ↦ f (0, Matrix.single i j 1, 0)
  have hf_eval : ∀ x' (Y : Matrix n n ℝ) z',
      f (x', Y, z') = dotProduct a x' + ⟪M, Y⟫_ℝ + dotProduct c z' := fun x' Y z' ↦ by
    have hp : (x', Y, z') =
        (∑ i, x' i • (Pi.single i (1 : ℝ), (0 : Matrix n n ℝ), (0 : n → ℝ))) +
        (∑ i, ∑ j, Y i j • ((0 : n → ℝ), Matrix.single i j (1 : ℝ), (0 : n → ℝ))) +
        (∑ i, z' i • ((0 : n → ℝ), (0 : Matrix n n ℝ), Pi.single i (1 : ℝ))) :=
      Prod.ext (funext fun _ ↦ by simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
        (Prod.ext (Matrix.ext fun _ _ ↦ by
          simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, Matrix.single_apply, ite_and])
          (funext fun _ ↦ by simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]))
    rw [hp, map_add, map_add, map_sum, map_sum, map_sum, Matrix.frobenius_real_inner_eq_sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp only [map_smul, smul_eq_mul, dotProduct, a]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦
        (map_sum f _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [map_smul, smul_eq_mul, M, Matrix.of_apply]; exact mul_comm _ _
    · simp only [map_smul, smul_eq_mul, dotProduct, c]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let Sig : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
  have hSig_symm : Sig.IsSymm := by ext i j; simp [Sig]; ring
  have hSig_inner : ∀ {Y : Matrix n n ℝ}, Y.IsSymm → ⟪Sig, Y⟫_ℝ = ⟪M, Y⟫_ℝ := fun {Y} hY ↦ by
    have htr : ⟪Mᵀ, Y⟫_ℝ = ⟪M, Y⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.transpose_apply, hY.apply j i]
    dsimp only [Sig]; rw [frobenius_inner_smul_left, RCLike.conj_to_real, inner_add_left, htr]; ring
  have hSig_psd : Sig.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSig_symm) fun v ↦ ?_
    rw [star_trivial]; by_contra hlt; push Not at hlt
    let r : ℝ := (|u| + 1) / (-(dotProduct v (Sig *ᵥ v)))
    have hr : 0 ≤ r := div_nonneg (by positivity) (by linarith)
    have h0 : Matrix.vecMulVec (0 : n → ℝ) (0 : n → ℝ) = 0 := by ext; simp
    have hfr := hfS ((0 : n → ℝ), r • Matrix.vecMulVec v v, (0 : n → ℝ))
      (subset_closure (subset_convexHull ℝ _ (mem_extendedSet.mpr ⟨fun _ ↦ Or.inl rfl,
        by rw [h0, sub_zero]; exact (vecMulVec_self_posSemidef v).smul hr, fun _ ↦ by simp⟩)))
    rw [hf_eval, ← hSig_inner ((vecMulVec_self_isSymm v).smul r), frobenius_inner_smul_right,
      frobenius_inner_vecMulVec_right] at hfr
    have hcalc : r * dotProduct v (Sig *ᵥ v) = -(|u| + 1) := by dsimp [r]; field_simp [hlt.ne]
    simp only [dotProduct_zero, zero_add, add_zero, hcalc] at hfr; linarith [neg_abs_le u]
  have hge : u ≤ ⟪Sig, X⟫_ℝ + dotProduct a x + dotProduct c z :=
    closure_convexHull_epigraph_linear_le a c (fun ⟨x', z', t'⟩ hp ↦ by
      rcases mem_epigraphSet.mp hp with ⟨hz', hqt', hsign'⟩
      have hlt' := (hfS (x', Matrix.vecMulVec x' x', z') (subset_closure (subset_convexHull ℝ _
        (mem_extendedSet.mpr ⟨hz', by simpa using Matrix.PosSemidef.zero, hsign'⟩)))).le
      rw [hf_eval, ← hSig_inner (vecMulVec_self_isSymm x'),
        frobenius_inner_vecMulVec_right] at hlt'; dsimp; linarith)
      (x, z, ⟪Sig, X⟫_ℝ) (hall Sig hSig_psd)
  rw [hSig_inner hXsym] at hge; linarith [hf_eval x X z]
/-- Skew-symmetric `Fin 2` counterexample showing `X.IsSymm` is necessary in the intersection
characterization of `closure (convexHull ℝ (extendedSet n))`. -/
theorem connection_part_b_nonsymm_counterexample :
    ∃ (x z : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosSemidef →
        (x, z, ⟪Q, X⟫_ℝ) ∈ closure (convexHull ℝ (epigraphSet Q))) ∧
      (x, X, z) ∉ closure (convexHull ℝ (extendedSet (Fin 2))) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  refine ⟨0, 0, X, fun Q hQ ↦ ?_, fun hmem ↦ ?_⟩
  · have hQsym : Q 1 0 = Q 0 1 := (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).apply 0 1
    have hinner : ⟪Q, X⟫_ℝ = 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp only [X, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
        zero_ne_one, one_ne_zero, and_false, false_and, mul_zero, mul_one, mul_neg, hQsym]; ring
    rw [hinner]; exact subset_closure (subset_convexHull ℝ _
      (mem_epigraphSet.mpr ⟨fun _ ↦ Or.inl rfl, by simp, fun _ ↦ by simp⟩))
  · have h01 : X 1 0 = X 0 1 := (mem_closure_convexHull_extendedSet_iff.mp hmem).1.apply 0 1
    simp [X] at h01; norm_num at h01

/-! ### Rank-one and conic quadratic validity -/
/-- Rank-one projection validity on `closure (convexHull ℝ (extendedSet n))`. -/
theorem mem_closure_convexHull_rankOneSet_of_mem_closure_convexHull_extendedSet {n : Type*}
    [Fintype n] {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ closure (convexHull ℝ (extendedSet n))) (d : n → ℝ) :
    (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∈ closure (convexHull ℝ (rankOneSet d)) :=
  rankOneSet_eq_epigraphSet_vecMulVec d ▸
    (mem_closure_convexHull_extendedSet_iff.mp h).2 _ (vecMulVec_self_posSemidef d)
/-- Rank-one projection validity on `extendedSet n`. -/
theorem mem_closure_convexHull_rankOneSet_of_mem_extendedSet {n : Type*} [Fintype n]
    {x z : n → ℝ} {X : Matrix n n ℝ} (h : (x, X, z) ∈ extendedSet n) (d : n → ℝ) :
    (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∈ closure (convexHull ℝ (rankOneSet d)) :=
  mem_closure_convexHull_rankOneSet_of_mem_closure_convexHull_extendedSet
    (subset_closure (subset_convexHull ℝ _ h)) d
/-- Valid support-aware conic quadratic inequality on `closure (convexHull ℝ (extendedSet n))`. -/
theorem valid_conic_quadratic_of_nonneg {n : Type*} [Fintype n] {x z d : n → ℝ} {X : Matrix n n ℝ}
    (hd : ∀ i, 0 ≤ d i) (h : (x, X, z) ∈ closure (convexHull ℝ (extendedSet n))) :
    InUnitBox z ∧ ((quadDiv (posPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, z i)) +
      quadDiv (negPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, (1 - z i))) : ℝ≥0∞) : EReal) ≤
        (⟪Matrix.vecMulVec d d, X⟫_ℝ : EReal) := by
  have hmem := mem_closure_convexHull_rankOneSet_of_mem_closure_convexHull_extendedSet h d
  rw [closure_convexHull_rankOneSet, mem_rankOneHullSet, posSupp_eq_suppFinset_of_nonneg hd,
    negSupp_eq_empty_of_nonneg hd] at hmem; simpa using hmem
/-- Valid support-aware conic quadratic inequality on `extendedSet n` for `d ≥ 0`. -/
theorem valid_conic_quadratic_of_mem_extendedSet {n : Type*} [Fintype n] {x z d : n → ℝ}
    {X : Matrix n n ℝ} (hd : ∀ i, 0 ≤ d i) (h : (x, X, z) ∈ extendedSet n) :
    InUnitBox z ∧ ((quadDiv (posPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, z i)) +
      quadDiv (negPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, (1 - z i))) : ℝ≥0∞) : EReal) ≤
        (⟪Matrix.vecMulVec d d, X⟫_ℝ : EReal) :=
  valid_conic_quadratic_of_nonneg hd (subset_closure (subset_convexHull ℝ _ h))

/-! ### Copositive reformulation of infinite conic quadratic families -/
private lemma forall_nonneg_posPart_sq_le_iff_isCopositive {n : Type*} [Fintype n] {s : ℝ}
    (hs : 0 ≤ s) {x : n → ℝ} {X : Matrix n n ℝ} (hX : (X - Matrix.vecMulVec x x).PosSemidef) :
    (∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
        posPart (dotProduct d x) ^ 2 ≤ dotProduct d (X *ᵥ d) * min 1 s) ↔
      (Matrix.borderBlock s (-x) X).IsSymmCopositive := by
  have hX_psd : X.PosSemidef := posSemidef_of_sub_vecMulVec hX
  have hdX_nn : ∀ d : n → ℝ, 0 ≤ dotProduct d (X *ᵥ d) := fun d ↦ by
    simpa only [star_trivial] using hX_psd.dotProduct_mulVec_nonneg d
  have h1_cop : (Matrix.borderBlock 1 (-x) X).IsSymmCopositive :=
    ((Matrix.posSemidef_borderBlock_one_iff (-x) X).mpr
      (by simpa only [vecMulVec_neg_self] using hX)).isSymmCopositive
  have hmin : (Matrix.borderBlock s (-x) X).IsSymmCopositive ↔
      (Matrix.borderBlock (min 1 s) (-x) X).IsSymmCopositive := by
    rw [Matrix.isSymmCopositive_borderBlock_min_iff]; exact ⟨fun h ↦ ⟨h1_cop, h⟩, And.right⟩
  have hbd : ∀ d, dotProduct (-x) d = -dotProduct d x := fun d ↦ by simp [dotProduct_comm]
  rw [hmin, Matrix.isSymmCopositive_borderBlock_min_one_iff hs hX_psd]; constructor
  · intro hall d hd hbd_le
    have hsq := hall d hd; rw [posPart_of_nonneg (by linarith [hbd d])] at hsq; rw [hbd d, neg_sq]
    exact ⟨dotProduct_sq_le_mulVec_of_sub_vecMulVec hX d,
      by nlinarith [hdX_nn d, min_le_right (1 : ℝ) s]⟩
  · intro hsch d hd
    rcases le_total (dotProduct d x) 0 with hdx | hdx
    · rw [posPart_of_nonpos hdx]; simpa using mul_nonneg (hdX_nn d) (le_min zero_le_one hs)
    · obtain ⟨h1, hs'⟩ := hsch d hd (by linarith [hbd d])
      rw [hbd d, neg_sq] at h1 hs'; rw [posPart_of_nonneg hdx]
      rcases min_cases (1 : ℝ) s with ⟨hm, -⟩ | ⟨hm, -⟩ <;> [rwa [hm, mul_one]; rwa [hm, mul_comm]]
private lemma forall_nonneg_negPart_sq_le_iff_isCopositive {n : Type*} [Fintype n] {s : ℝ}
    (hs : 0 ≤ s) {x : n → ℝ} {X : Matrix n n ℝ} (hX : (X - Matrix.vecMulVec x x).PosSemidef) :
    (∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
        negPart (dotProduct d x) ^ 2 ≤ dotProduct d (X *ᵥ d) * min 1 s) ↔
      (Matrix.borderBlock s x X).IsSymmCopositive := by
  have hiff := forall_nonneg_posPart_sq_le_iff_isCopositive hs
    (vecMulVec_neg_self x ▸ hX : (X - Matrix.vecMulVec (-x) (-x)).PosSemidef)
  simp only [neg_neg] at hiff; rw [← hiff]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_; rw [dotProduct_neg, posPart_neg, neg_sq]
/-- Compact copositive reformulation of `X ⪰ x xᵀ` and the nonnegative rank-one family. -/
theorem posSemidef_and_forall_nonneg_rankOne_iff_copositive {n : Type*} [Fintype n] {x z : n → ℝ}
    {X : Matrix n n ℝ} (hz0 : 0 ≤ ∑ i, z i) (hz1 : 0 ≤ ∑ i, (1 - z i)) :
    ((X - Matrix.vecMulVec x x).PosSemidef ∧ ∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
      ((quadDiv (posPart (dotProduct d x)) (min 1 (∑ i, z i)) +
        quadDiv (negPart (dotProduct d x)) (min 1 (∑ i, (1 - z i))) : ℝ≥0∞) : EReal) ≤
          (⟪Matrix.vecMulVec d d, X⟫_ℝ : EReal)) ↔
      (X - Matrix.vecMulVec x x).PosSemidef ∧
        (Matrix.borderBlock (∑ i, z i) (-x) X).IsSymmCopositive ∧
        (Matrix.borderBlock (∑ i, (1 - z i)) x X).IsSymmCopositive := by
  refine and_congr_right fun hX ↦ ?_; have hX_psd : X.PosSemidef := posSemidef_of_sub_vecMulVec hX
  rw [← forall_nonneg_posPart_sq_le_iff_isCopositive hz0 hX,
    ← forall_nonneg_negPart_sq_le_iff_isCopositive hz1 hX, ← forall_and]
  refine forall_congr' fun d ↦ ?_; rw [← imp_and]; refine imp_congr_right fun _ ↦ ?_
  rw [frobenius_inner_vecMulVec_self, quadDiv_posPart_add_negPart_le_coe_iff _
    (le_min zero_le_one hz0) (le_min zero_le_one hz1)]
  exact ⟨And.right, fun h ↦ ⟨by simpa using hX_psd.dotProduct_mulVec_nonneg d, h⟩⟩
/-- Unit-box specialization via `rankOneRelaxPos`. -/
theorem posSemidef_and_forall_nonneg_mem_rankOneRelaxPos_iff_copositive {n : Type*} [Fintype n]
    {x z : n → ℝ} {X : Matrix n n ℝ} (hz : InUnitBox z) :
    ((X - Matrix.vecMulVec x x).PosSemidef ∧ ∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
        (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∈ rankOneRelaxPos d) ↔
      (X - Matrix.vecMulVec x x).PosSemidef ∧
        (Matrix.borderBlock (∑ i, z i) (-x) X).IsSymmCopositive ∧
        (Matrix.borderBlock (∑ i, (1 - z i)) x X).IsSymmCopositive := by
  rw [← posSemidef_and_forall_nonneg_rankOne_iff_copositive
    (Finset.sum_nonneg fun i _ ↦ (hz i).1) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2)]
  refine and_congr_right fun _ ↦ forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_rankOneRelaxPos]; exact ⟨And.right, fun h ↦ ⟨hz, h⟩⟩

/-! ### Principal-submatrix copositive valid inequalities -/
private lemma exists_ge_borderBlock_psd {m : Type*} [Fintype m] {x z : m → ℝ}
    {X : Matrix m m ℝ} (hz : IsBinary z) (hX : (X - Matrix.vecMulVec x x).PosSemidef)
    (hsign : OneSidedSignIndicator x z) :
    ∃ g : m → ℝ, (∀ i, x i ≤ g i) ∧ (Matrix.borderBlock (∑ i, z i) (-g) X).PosSemidef := by
  rcases sum_binary_eq_zero_or_ge_one Finset.univ hz with hz0 | hge1
  · refine ⟨0, fun i ↦ (oneSidedSignIndicator_iff_of_isBinary hz).mp hsign i
      (hz0 i (Finset.mem_univ i)), ?_⟩
    rw [Finset.sum_eq_zero fun i _ ↦ hz0 i (Finset.mem_univ i), neg_zero]
    exact (Matrix.posSemidef_borderBlock_zero_iff 0 X).mpr ⟨rfl, posSemidef_of_sub_vecMulVec hX⟩
  · refine ⟨x, fun _ ↦ le_rfl, Matrix.posSemidef_borderBlock_mono hge1 ?_⟩
    rw [Matrix.posSemidef_borderBlock_one_iff, vecMulVec_neg_self]; exact hX
private lemma submatrix_copositive_of_oneSided {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (hz : IsBinary z) (hX : (X - Matrix.vecMulVec x x).PosSemidef)
    (hsign : OneSidedSignIndicator x z) (S : Finset n) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  have hXS := submatrix_sub_vecMulVec_posSemidef hX S
  obtain ⟨g, hg, hp⟩ := exists_ge_borderBlock_psd (fun i ↦ hz i.1) hXS (fun i ↦ hsign i.1)
  rw [Finset.sum_coe_sort S z] at hp
  exact (isCopositive_borderBlock_neg_iff_exists_ge_posSemidef (x := fun i ↦ x i.1)
    (posSemidef_of_sub_vecMulVec hXS)).mpr ⟨g, hg, hp⟩
/-- Validity of the two principal-submatrix copositive inequalities on `extendedSet n`. -/
theorem valid_submatrix_copositive_of_mem_extendedSet {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ extendedSet n) (S : Finset n) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ∧
    (Matrix.borderBlock (∑ i ∈ S, (1 - z i)) (fun i : {i : n // i ∈ S} ↦ x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  rcases mem_extendedSet.mp h with ⟨hz, hX, hsign⟩; obtain ⟨hz', hs'⟩ := flip_signIndicator hz hsign
  refine ⟨submatrix_copositive_of_oneSided hz hX hsign.oneSidedSignIndicator S, ?_⟩
  simpa using submatrix_copositive_of_oneSided hz' (vecMulVec_neg_self x ▸ hX) hs' S
/-- Validity of the two principal-submatrix copositive inequalities on the closed convex hull. -/
theorem valid_submatrix_copositive_of_mem_closure_convexHull_extendedSet {n : Type*} {x z : n → ℝ}
    {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ (extendedSet n))) (S : Finset n) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ∧
    (Matrix.borderBlock (∑ i ∈ S, (1 - z i)) (fun i : {i : n // i ∈ S} ↦ x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  have hsub : ∀ u : n → ℝ, (S.card : ℝ) + ∑ i ∈ S, (-1 : ℝ) * u i = ∑ i ∈ S, (1 - u i) :=
    fun u ↦ by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, sub_eq_add_neg]; simp
  refine ⟨?_, ?_⟩
  · simpa using closure_convexHull_borderBlock_cone (extendedSet n) S
      Matrix.isClosed_setOf_isSymmCopositive
      (fun hu hv h₁ h₂ ↦ (h₁.smul hu).add (h₂.smul hv)) 0 1 (-1)
      (fun _ hp ↦ by simpa using (valid_submatrix_copositive_of_mem_extendedSet hp S).1) h
  · simpa only [hsub, one_mul] using closure_convexHull_borderBlock_cone (extendedSet n) S
      Matrix.isClosed_setOf_isSymmCopositive
      (fun hu hv h₁ h₂ ↦ (h₁.smul hu).add (h₂.smul hv))
      (S.card : ℝ) (-1) 1 (fun _ hp ↦ by
        simpa only [hsub, one_mul] using (valid_submatrix_copositive_of_mem_extendedSet hp S).2) h
/-- Equivalence between the nonnegative rank-one hull family and all principal-submatrix copositive
inequalities under `X ⪰ x xᵀ`. -/
theorem forall_nonneg_mem_closure_convexHull_rankOneSet_iff_submatrix_copositive {n : Type*}
    [Fintype n] {x z : n → ℝ} {X : Matrix n n ℝ} (hX : (X - Matrix.vecMulVec x x).PosSemidef) :
    (∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
        (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∈ closure (convexHull ℝ (rankOneSet d))) ↔
      ∀ S : Finset n,
        (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
          (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ∧
        (Matrix.borderBlock (∑ i ∈ S, (1 - z i)) (fun i : {i : n // i ∈ S} ↦ x i.1)
          (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  classical
  refine ⟨fun hall S ↦ ?_, fun hcop ↦ ?_⟩
  · have hz : InUnitBox z :=
      (mem_rankOneHullSet.mp (closure_convexHull_rankOneSet (0 : n → ℝ) ▸ hall 0 fun _ ↦ le_rfl)).1
    have hXS := submatrix_sub_vecMulVec_posSemidef hX S
    change (Matrix.borderBlock (∑ i ∈ S, z i) (-(fun i : {i : n // i ∈ S} ↦ x i.1))
        (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ∧
      (Matrix.borderBlock (∑ i ∈ S, (1 - z i)) (fun i : {i : n // i ∈ S} ↦ x i.1)
        (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive
    rw [← forall_nonneg_posPart_sq_le_iff_isCopositive (Finset.sum_nonneg fun i _ ↦ (hz i).1) hXS,
      ← forall_nonneg_negPart_sq_le_iff_isCopositive
        (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2) hXS, ← forall_and]
    intro dS; rw [← imp_and]; intro hdS
    let d : n → ℝ := fun i ↦ if hi : i ∈ S then dS ⟨i, hi⟩ else 0
    have hd : ∀ i, 0 ≤ d i := fun i ↦ by by_cases hi : i ∈ S <;> simp [d, hi, hdS]
    have hmem := hall d hd
    rw [closure_convexHull_rankOneSet, mem_rankOneHullSet, posSupp_eq_suppFinset_of_nonneg hd,
      negSupp_eq_empty_of_nonneg hd, frobenius_inner_vecMulVec_self] at hmem
    simp only [Finset.sum_empty, add_zero, zero_add] at hmem
    obtain ⟨hdx, hdX⟩ := dotProduct_eq_submatrix_of_eq_zero S (d := d)
      (fun i hi ↦ by simp [d, hi]) x X
    have hd_sub : (fun i : {i : n // i ∈ S} ↦ d i.1) = dS := funext fun i ↦ dite_eq_left i.2
    have hsupp_sub : suppFinset d ⊆ S := fun i hi ↦ by
      by_contra hni; exact (mem_suppFinset.mp hi) (by simp [d, hni])
    obtain ⟨ht, hp, hn⟩ := (quadDiv_posPart_add_negPart_le_coe_iff _
      (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1))
      (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2)) _).mp hmem.2
    rw [hd_sub] at hdx hdX; rw [hdx, hdX] at hp hn; rw [hdX] at ht
    exact ⟨hp.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun i _ _ ↦ (hz i).1)) ht),
      hn.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun i _ _ ↦ sub_nonneg.mpr (hz i).2)) ht)⟩
  · have hz : InUnitBox z := fun i ↦ by
      obtain ⟨h1, h2⟩ := hcop {i}
      have ha1 := (Matrix.isSymmCopositive_borderBlock_iff.mp h1).1
      have ha2 := (Matrix.isSymmCopositive_borderBlock_iff.mp h2).1
      rw [Finset.sum_singleton] at ha1 ha2; exact ⟨ha1, by linarith⟩
    intro d hd; let S : Finset n := suppFinset d; obtain ⟨hcop1, hcop2⟩ := hcop S
    have hXS := submatrix_sub_vecMulVec_posSemidef hX S
    have hzS0 : 0 ≤ ∑ i ∈ S, z i := Finset.sum_nonneg fun i _ ↦ (hz i).1
    have hzS1 : 0 ≤ ∑ i ∈ S, (1 - z i) := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2
    have hpos := (forall_nonneg_posPart_sq_le_iff_isCopositive hzS0 hXS).mpr hcop1
      (fun i ↦ d i.1) fun i ↦ hd i.1
    have hneg := (forall_nonneg_negPart_sq_le_iff_isCopositive hzS1 hXS).mpr hcop2
      (fun i ↦ d i.1) fun i ↦ hd i.1
    obtain ⟨hdx, hdX⟩ := dotProduct_eq_submatrix_of_eq_zero S
      (fun i hi ↦ not_not.mp (mt mem_suppFinset.mpr hi)) x X
    rw [closure_convexHull_rankOneSet, mem_rankOneHullSet, posSupp_eq_suppFinset_of_nonneg hd,
      negSupp_eq_empty_of_nonneg hd, frobenius_inner_vecMulVec_self]
    simp only [Finset.sum_empty, add_zero, zero_add]
    refine ⟨hz, (quadDiv_posPart_add_negPart_le_coe_iff _ (le_min zero_le_one hzS0)
      (le_min zero_le_one hzS1) _).mpr ?_⟩; rw [hdx, hdX]
    exact ⟨by rw [← hdX]; simpa using (posSemidef_of_sub_vecMulVec hX).dotProduct_mulVec_nonneg d,
      hpos, hneg⟩
/-- `Fin 2` counterexample showing `(X - vecMulVec x x).PosSemidef` is necessary for the
principal-submatrix copositive characterization of the nonnegative rank-one hull family. -/
theorem validXSupport_without_psd_counterexample :
    ∃ (x z d : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      IsBinary z ∧ SignIndicator x z ∧ X.PosSemidef ∧ (∀ i, 0 ≤ d i) ∧
      (∀ S : Finset (Fin 2),
        (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : Fin 2 // i ∈ S} ↦ -x i.1)
          (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ∧
        (Matrix.borderBlock (∑ i ∈ S, (1 - z i)) (fun i : {i : Fin 2 // i ∈ S} ↦ x i.1)
          (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive) ∧
      (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∉ closure (convexHull ℝ (rankOneSet d)) := by
  let v1 : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨v1, v1, v1, 1, fun _ ↦ Or.inr rfl, fun _ ↦ by simp [v1], Matrix.PosSemidef.one,
    fun _ ↦ zero_le_one, fun S ↦ ?_, ?_⟩
  · have h1S : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix
        (Subtype.val : {i : Fin 2 // i ∈ S} → Fin 2) Subtype.val = 1 :=
      Matrix.submatrix_one _ Subtype.val_injective
    refine ⟨(Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_).isSymmCopositive, ?_⟩
    · rw [isHermitian_iff_isSymm, isSymm_borderBlock_iff, h1S]; exact Matrix.isSymm_one
    · rw [star_trivial, Matrix.dotProduct_borderBlock_mulVec, h1S, Matrix.one_mulVec]
      have hsq : w (.inl ()) ^ 2 * (∑ i ∈ S, v1 i) +
          2 * w (.inl ()) * dotProduct (fun i : {i : Fin 2 // i ∈ S} ↦ -v1 i.1) (w ∘ Sum.inr) +
          dotProduct (w ∘ Sum.inr) (w ∘ Sum.inr) =
          ∑ i : {i : Fin 2 // i ∈ S}, (w (.inl ()) - w (.inr i)) ^ 2 := by
        rw [← Finset.sum_coe_sort S v1, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [v1, Function.comp_apply]; ring
      rw [hsq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · rw [show ∑ i ∈ S, (1 - v1 i) = 0 from Finset.sum_eq_zero fun _ _ ↦ by simp [v1], h1S,
        Matrix.isSymmCopositive_borderBlock_zero_iff]
      exact ⟨Matrix.PosSemidef.one.isSymmCopositive, fun _ ↦ zero_le_one⟩
  · rw [closure_convexHull_rankOneSet, mem_rankOneHullSet]; rintro ⟨hz_box, hle⟩
    have hd1 : ⟪Matrix.vecMulVec v1 v1, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 2 := by
      rw [frobenius_inner_vecMulVec_self, Matrix.one_mulVec]; simp [dotProduct, v1]
    rw [posSupp_eq_univ_of_pos fun _ ↦ zero_lt_one, negSupp_eq_empty_of_nonneg fun _ ↦ zero_le_one,
      show dotProduct v1 v1 = 2 by simp [dotProduct, v1], hd1] at hle
    simp only [Finset.sum_empty, add_zero, zero_add, show ∑ i : Fin 2, v1 i = 2 by simp [v1]] at hle
    obtain ⟨-, hp, -⟩ := (quadDiv_posPart_add_negPart_le_coe_iff 2 (by norm_num : (0 : ℝ) ≤ min 1 2)
      (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz_box i).2)) 2).mp hle
    rw [posPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp; norm_num at hp

/-! ### Exact semidefinite liftings -/
/-- Equivalence between the two copositive constraints and the extended SDP system for `X ⪰ 0`. -/
theorem copositive_constraints_iff_sdp_system {n : Type*} [Fintype n] {x z : n → ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ((Matrix.borderBlock (∑ i, z i) (-x) X).IsSymmCopositive ∧
      (Matrix.borderBlock (∑ i, (1 - z i)) x X).IsSymmCopositive) ↔
      ∃ g h : n → ℝ, (∀ i, h i ≤ x i) ∧ (∀ i, x i ≤ g i) ∧
        (Matrix.borderBlock (∑ i, z i) (-g) X).PosSemidef ∧
        (Matrix.borderBlock (∑ i, (1 - z i)) h X).PosSemidef := by
  rw [isCopositive_borderBlock_neg_iff_exists_ge_posSemidef hX, sdp_exactness hX]
  exact ⟨fun ⟨⟨g, hg, hg_psd⟩, ⟨h, hh, hh_psd⟩⟩ ↦ ⟨g, h, hh, hg, hg_psd, hh_psd⟩,
    fun ⟨g, h, hh, hg, hg_psd, hh_psd⟩ ↦ ⟨⟨g, hg, hg_psd⟩, ⟨h, hh, hh_psd⟩⟩⟩
/-- Equivalence between the two copositive constraints and the SDP system under `X ⪰ x xᵀ`. -/
theorem copositive_constraints_iff_sdp_system_of_sub_vecMulVec {n : Type*} [Fintype n]
    {x z : n → ℝ} {X : Matrix n n ℝ} (hX : (X - Matrix.vecMulVec x x).PosSemidef) :
    ((Matrix.borderBlock (∑ i, z i) (-x) X).IsSymmCopositive ∧
      (Matrix.borderBlock (∑ i, (1 - z i)) x X).IsSymmCopositive) ↔
      ∃ g h : n → ℝ, (∀ i, h i ≤ x i) ∧ (∀ i, x i ≤ g i) ∧
        (Matrix.borderBlock (∑ i, z i) (-g) X).PosSemidef ∧
        (Matrix.borderBlock (∑ i, (1 - z i)) h X).PosSemidef :=
  copositive_constraints_iff_sdp_system (posSemidef_of_sub_vecMulVec hX)
/-- Direct binary case-analysis validity of the extended SDP system on `extendedSet n`. -/
theorem valid_sdp_system_of_mem_extendedSet {n : Type*} [Fintype n] {x z : n → ℝ}
    {X : Matrix n n ℝ} (h : (x, X, z) ∈ extendedSet n) :
    ∃ g h : n → ℝ, (∀ i, h i ≤ x i) ∧ (∀ i, x i ≤ g i) ∧
      (Matrix.borderBlock (∑ i, z i) (-g) X).PosSemidef ∧
      (Matrix.borderBlock (∑ i, (1 - z i)) h X).PosSemidef := by
  rcases mem_extendedSet.mp h with ⟨hz, hX, hsign⟩; obtain ⟨hz', hs'⟩ := flip_signIndicator hz hsign
  obtain ⟨g, hg, hg_psd⟩ := exists_ge_borderBlock_psd hz hX hsign.oneSidedSignIndicator
  obtain ⟨g', hg', hg'_psd⟩ := exists_ge_borderBlock_psd hz' (vecMulVec_neg_self x ▸ hX) hs'
  exact ⟨g, -g', fun i ↦ neg_le.mp (hg' i), hg, hg_psd, hg'_psd⟩
/-- Validity of the extended SDP system on `closure (convexHull ℝ (extendedSet n))`. -/
theorem valid_sdp_system_of_mem_closure_convexHull_extendedSet {n : Type*} [Fintype n]
    {x z : n → ℝ} {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ (extendedSet n))) :
    ∃ g h : n → ℝ, (∀ i, h i ≤ x i) ∧ (∀ i, x i ≤ g i) ∧
      (Matrix.borderBlock (∑ i, z i) (-g) X).PosSemidef ∧
      (Matrix.borderBlock (∑ i, (1 - z i)) h X).PosSemidef := by
  have hX := posSemidef_sub_vecMulVec_of_mem_closure_convexHull (extendedSet n)
    (fun _ hp ↦ (mem_extendedSet.mp hp).2.1) h
  obtain ⟨h1, h2⟩ := valid_submatrix_copositive_of_mem_closure_convexHull_extendedSet h Finset.univ
  let f : Unit ⊕ n → Unit ⊕ {i : n // i ∈ (Finset.univ : Finset n)} :=
    Sum.map id fun i ↦ ⟨i, Finset.mem_univ i⟩
  have hpull : ∀ (s : ℝ) (b : n → ℝ), Matrix.borderBlock s b X =
      (Matrix.borderBlock s (fun i : {i : n // i ∈ (Finset.univ : Finset n)} ↦ b i.1)
        (X.submatrix Subtype.val Subtype.val)).submatrix f f := fun _ _ ↦ by
    ext c d; rcases c with _ | _ <;> rcases d with _ | _ <;> simp [f]
  exact (copositive_constraints_iff_sdp_system_of_sub_vecMulVec hX).mp
    ⟨hpull (∑ i, z i) (-x) ▸ h1.submatrix f, hpull (∑ i, (1 - z i)) x ▸ h2.submatrix f⟩

/-! ### One-sided and zero-indicator extended sets -/
/-- Valid one-sided conic quadratic inequality on the one-sided closed convex hull. -/
theorem valid_oneSided_conic_quadratic_of_nonneg {n : Type*} [Fintype n] {x z d : n → ℝ}
    {X : Matrix n n ℝ} (hd : ∀ i, 0 ≤ d i)
    (h : (x, X, z) ∈ closure (convexHull ℝ (oneSidedExtendedSet n))) :
    (x, z, ⟪Matrix.vecMulVec d d, X⟫_ℝ) ∈ oneSidedRankOneHullSet d := by
  rw [← closure_convexHull_oneSidedRankOneSet_of_nonneg hd,
    oneSidedRankOneSet_eq_oneSidedEpigraphSet_vecMulVec]
  refine epigraphProj_mem_closure_convexHull (Matrix.vecMulVec d d) ?_ h
  rintro _ ⟨⟨x', X', z'⟩, hp, rfl⟩; rcases mem_oneSidedExtendedSet.mp hp with ⟨hz', hX', hsign'⟩
  exact mem_oneSidedEpigraphSet.mpr
    ⟨hz', dotProduct_mulVec_le_frobenius_inner (vecMulVec_self_posSemidef d) hX', hsign'⟩
/-- Equivalence between the principal-submatrix copositive constraint and its SDP reformulation. -/
theorem oneSided_submatrix_copositive_iff_sdp {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (S : Finset n)
    (hXS : (X.submatrix (Subtype.val : {i : n // i ∈ S} → n) Subtype.val).PosSemidef) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive ↔
      ∃ g : {i : n // i ∈ S} → ℝ, (∀ i, x i.1 ≤ g i) ∧
        (Matrix.borderBlock (∑ i ∈ S, z i) (-g)
          (X.submatrix Subtype.val Subtype.val)).PosSemidef :=
  isCopositive_borderBlock_neg_iff_exists_ge_posSemidef (x := fun i ↦ x i.1) hXS
/-- Validity of the one-sided principal-submatrix copositive constraint on `oneSidedExtendedSet`. -/
theorem valid_oneSided_submatrix_copositive {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ oneSidedExtendedSet n) (S : Finset n) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  rcases mem_oneSidedExtendedSet.mp h with ⟨hz, hX, hs⟩
  exact submatrix_copositive_of_oneSided hz hX hs S
/-- Validity of the one-sided principal-submatrix copositive constraint on the closed hull. -/
theorem valid_oneSided_submatrix_copositive_of_mem_closure_convexHull {n : Type*} {x z : n → ℝ}
    {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ (oneSidedExtendedSet n)))
    (S : Finset n) : (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ -x i.1)
      (X.submatrix Subtype.val Subtype.val)).IsSymmCopositive := by
  simpa using closure_convexHull_borderBlock_cone (oneSidedExtendedSet n) S
    Matrix.isClosed_setOf_isSymmCopositive (fun hu hv h₁ h₂ ↦ (h₁.smul hu).add (h₂.smul hv)) 0 1
    (-1) (fun _ hp ↦ by simpa using valid_oneSided_submatrix_copositive hp S) h
/-- Validity of the extended SDP reformulation on the one-sided closed convex hull. -/
theorem valid_oneSided_submatrix_sdp {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ closure (convexHull ℝ (oneSidedExtendedSet n))) (S : Finset n) :
    ∃ g : {i : n // i ∈ S} → ℝ, (∀ i, x i.1 ≤ g i) ∧
      (Matrix.borderBlock (∑ i ∈ S, z i) (-g)
        (X.submatrix Subtype.val Subtype.val)).PosSemidef := by
  have hXS := submatrix_sub_vecMulVec_of_mem_closure_convexHull (oneSidedExtendedSet n)
    (fun _ hp ↦ (mem_oneSidedExtendedSet.mp hp).2.1) S h
  exact (oneSided_submatrix_copositive_iff_sdp S (posSemidef_of_sub_vecMulVec hXS)).mp
    (valid_oneSided_submatrix_copositive_of_mem_closure_convexHull h S)
/-- Sign symmetry of positive semidefiniteness for bordered block matrices. -/
theorem posSemidef_borderBlock_neg_iff {n : Type*} [Finite n] (a : ℝ) (b : n → ℝ)
    (Y : Matrix n n ℝ) :
    (Matrix.borderBlock a b Y).PosSemidef ↔ (Matrix.borderBlock a (-b) Y).PosSemidef := by
  let _ := Fintype.ofFinite n
  have haux : ∀ b' : n → ℝ, (Matrix.borderBlock a b' Y).PosSemidef →
      (Matrix.borderBlock a (-b') Y).PosSemidef := fun b' hpos ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpos ⊢; refine ⟨?_, fun w ↦ ?_⟩
    · have hH := hpos.1
      rw [Matrix.isHermitian_iff_isSymm, Matrix.isSymm_borderBlock_iff] at hH ⊢; exact hH
    · let w' : Unit ⊕ n → ℝ := Sum.elim (fun u ↦ -w (.inl u)) (w ∘ Sum.inr); have hw' := hpos.2 w'
      rw [star_trivial, Matrix.dotProduct_borderBlock_mulVec] at hw' ⊢
      have hinl : w' (.inl ()) = -w (.inl ()) := rfl; have hcomp : w' ∘ Sum.inr = w ∘ Sum.inr := rfl
      rw [hinl, hcomp] at hw'; rw [neg_dotProduct]; nlinarith [neg_sq (w (.inl ()))]
  exact ⟨haux b, fun h ↦ by simpa only [neg_neg] using haux (-b) h⟩
/-- On `indicatorExtendedSet n`, `Matrix.borderBlock (∑ i ∈ S, z i) x_S X_S` is PSD directly. -/
theorem indicatorExtendedSet_submatrix_psd {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ}
    (h : (x, X, z) ∈ indicatorExtendedSet n) (S : Finset n) :
    (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ x i.1)
      (X.submatrix Subtype.val Subtype.val)).PosSemidef := by
  rcases mem_indicatorExtendedSet.mp h with ⟨hz, hX, hz0⟩
  let xS : {i : n // i ∈ S} → ℝ := fun i ↦ x i.1
  let XS : Matrix {i : n // i ∈ S} {i : n // i ∈ S} ℝ := X.submatrix Subtype.val Subtype.val
  have hXS_sub := submatrix_sub_vecMulVec_posSemidef hX S
  rcases sum_binary_eq_zero_or_ge_one S hz with h0 | hge1
  · have hx0 : xS = 0 := funext fun i ↦ (zeroIndicator_iff_of_isBinary hz).mp hz0 i.1 (h0 i.1 i.2)
    change (Matrix.borderBlock (∑ i ∈ S, z i) xS XS).PosSemidef
    rw [Finset.sum_eq_zero fun i hi ↦ h0 i hi, hx0]
    exact (posSemidef_borderBlock_zero_iff 0 XS).mpr ⟨rfl, posSemidef_of_sub_vecMulVec hXS_sub⟩
  · exact Matrix.posSemidef_borderBlock_mono hge1
      ((Matrix.posSemidef_borderBlock_one_iff xS XS).mpr hXS_sub)
/-- Validity of `Matrix.borderBlock (∑ i ∈ S, z i) x_S X_S` PSD on the closed convex hull. -/
theorem indicatorExtendedSet_submatrix_psd_of_mem_closure_convexHull {n : Type*} {x z : n → ℝ}
    {X : Matrix n n ℝ} (h : (x, X, z) ∈ closure (convexHull ℝ (indicatorExtendedSet n)))
    (S : Finset n) : (Matrix.borderBlock (∑ i ∈ S, z i) (fun i : {i : n // i ∈ S} ↦ x i.1)
      (X.submatrix Subtype.val Subtype.val)).PosSemidef := by
  simpa using closure_convexHull_borderBlock_cone (indicatorExtendedSet n) S
    isClosed_setOfPred_posSemidef (fun hu hv h₁ h₂ ↦ (h₁.smul hu).add (h₂.smul hv)) 0 1 1
    (fun _ hp ↦ by simpa using indicatorExtendedSet_submatrix_psd hp S) h

end Papers.arxiv_2504_16330
