module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.BadValues
public import Papers.arxiv_2511_17227.PointwiseUniform
public import Papers.arxiv_2511_17227.QuantumComm
public import CslibFrontier.Computability.DecisionTree.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Decision Tree Yielding Dense Rectangles

Formalization of Section 4 (`contents/construct.tex` and `contents/algorithm.tex`) of
arXiv:2511.17227:
- **Definition 4.1 (`def:rectangle_density`)**: `IsDenseRectangle J z U V` (`G^{\bar J}(x, y) = z`
  on `U × V`, and `X_J, Y_J` are both `0.99`-dense);
- **Algorithm 1 (`alg:construct_rectangle`)**: recursive decision tree construction simulating a
  `c`-bit deterministic classical protocol while preserving rectangle density;
- **Loop-invariant Proposition (`contents/construct.tex:72-75`)** and potential function
  `Δ(U, V, J) = 2 b |J| - H_∞(X_J) - H_∞(Y_J)` analysis;
- **Lemma 4.2 (`lem:construct_rectangle`)**: for `n ≥ 2^21` and `b ≥ 20 log₂ n`, there is a
  deterministic decision tree of depth `≤ 200 c / b` such that for every input `z ∈ {0, 1}^n`, its
  output `(m, U, V)` satisfies `U × V ⊆ R_m` and `IsDenseRectangle (T.queries z)ᶜ z U V`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset

/-! ### Coordinate-projected uniform distributions and Definition 4.1 (`def:rectangle_density`) -/

/-- Marginal on coordinates `J ⊆ [n]` of the uniform distribution over a nonempty finite set
`U ⊆ Λ^n`. -/
@[expose] noncomputable def unifOnCoord {n b : ℕ} (J : Finset (Fin n))
    (U : Finset (Fin n → BitString b)) (hU : U.Nonempty) : FinDist (J → BitString b) :=
  (FinDist.uniformOfFinset U hU).map fun x i => x i.1

/-- **Definition 4.1 (`def:rectangle_density`)**: A rectangle `R = U × V ⊆ Λ^n × Λ^n` is dense on
`(J, z)` (where `J ⊆ [n]` and `z : ↥Jᶜ → Bool`) if `U, V` are nonempty, `G^{\bar J}(x, y) = z` for
all `(x, y) ∈ U × V`, and `X_J` (`X ~ U`) and `Y_J` (`Y ~ V`) are both `0.99`-dense. -/
@[expose] def IsDenseRectangle {n b : ℕ} (J : Finset (Fin n)) (z : ↥Jᶜ → Bool)
    (U V : Finset (Fin n → BitString b)) : Prop :=
  ∃ (hU : U.Nonempty) (hV : V.Nonempty),
    (∀ x ∈ U, ∀ y ∈ V, ∀ i : ↥Jᶜ, ipGadget (x i.1) (y i.1) = z i) ∧
    (unifOnCoord J U hU).IsDense (99 / 100 : ℝ) ∧
    (unifOnCoord J V hV).IsDense (99 / 100 : ℝ)

/-! ### Helper lemmas on `unifOnCoord`, conditioning, and min-entropy potential -/

/-- Point mass of `unifOnCoord J U hU` equals the fraction of `U` matching `a` on `J`. -/
theorem unifOnCoord_prob {n b : ℕ} (J : Finset (Fin n))
    (U : Finset (Fin n → BitString b)) (hU : U.Nonempty) (a : J → BitString b) :
    (unifOnCoord J U hU).prob a =
      ((U.filter fun x => (fun i : J => x i.1) = a).card : ℝ) / (U.card : ℝ) := by
  rw [unifOnCoord, FinDist.map_prob]
  simp only [FinDist.uniformOfFinset_prob]
  have hfilt : (∑ x : Fin n → BitString b with (fun i : J => x i.1) = a,
      if x ∈ U then (U.card : ℝ)⁻¹ else 0) =
      ∑ _x ∈ U.filter (fun x => (fun i : J => x i.1) = a), (U.card : ℝ)⁻¹ := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ U) (fun x _ hx => by simp [hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases ha : (fun i : J => x i.1) = a <;> simp [hx, ha]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem unifOnCoord_marginal {n b : ℕ} {J I : Finset (Fin n)} (hIJ : I ⊆ J)
    (U : Finset (Fin n → BitString b)) (hU : U.Nonempty) :
    (unifOnCoord J U hU).marginal hIJ = unifOnCoord I U hU := by
  ext a
  rw [FinDist.marginal_prob]
  simp only [unifOnCoord, FinDist.map_prob]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : Fin n → BitString b => fun i : J => x i.1)
    (t := Finset.univ.filter fun w : J → BitString b => FinDist.restrictVec hIJ w = a)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    constructor
    · intro hx; exact ⟨by rw [← hw, ← hx]; rfl, hx⟩
    · exact fun h => h.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx

private theorem unifOnCoord_prob_subset_le {n b : ℕ} (J : Finset (Fin n))
    {U U' : Finset (Fin n → BitString b)} (hsub : U' ⊆ U)
    (hU : U.Nonempty) (hU' : U'.Nonempty) (a : J → BitString b) :
    (unifOnCoord J U' hU').prob a ≤
      ((U.card : ℝ) / (U'.card : ℝ)) * (unifOnCoord J U hU).prob a := by
  rw [unifOnCoord_prob, unifOnCoord_prob]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'.card_pos
  have hcard : ((U'.filter fun x => (fun i : J => x i.1) = a).card : ℝ) ≤
      ((U.filter fun x => (fun i : J => x i.1) = a).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  rw [mul_comm, div_mul_div_cancel₀ hUpos.ne']
  exact div_le_div_of_nonneg_right hcard hU'pos.le

private theorem minEntropy_subset_ge {n b : ℕ} (J : Finset (Fin n))
    {U U' : Finset (Fin n → BitString b)} (hsub : U' ⊆ U)
    (hU : U.Nonempty) (hU' : U'.Nonempty) :
    (unifOnCoord J U hU).minEntropy - Real.logb 2 ((U.card : ℝ) / (U'.card : ℝ)) ≤
      (unifOnCoord J U' hU').minEntropy := by
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'.card_pos
  rw [FinDist.le_minEntropy_iff]
  intro a
  have hle1 := unifOnCoord_prob_subset_le J hsub hU hU' a
  have hle2 : (unifOnCoord J U hU).prob a ≤ (2 : ℝ) ^ (-(unifOnCoord J U hU).minEntropy) :=
    (FinDist.le_minEntropy_iff _ _).mp le_rfl a
  calc (unifOnCoord J U' hU').prob a
      ≤ ((U.card : ℝ) / (U'.card : ℝ)) * (unifOnCoord J U hU).prob a := hle1
    _ ≤ ((U.card : ℝ) / (U'.card : ℝ)) * (2 : ℝ) ^ (-(unifOnCoord J U hU).minEntropy) :=
        mul_le_mul_of_nonneg_left hle2 (by positivity)
    _ = (2 : ℝ) ^ (Real.logb 2 ((U.card : ℝ) / (U'.card : ℝ))) *
          (2 : ℝ) ^ (-(unifOnCoord J U hU).minEntropy) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hUpos hU'pos)]
    _ = (2 : ℝ) ^ (-((unifOnCoord J U hU).minEntropy -
          Real.logb 2 ((U.card : ℝ) / (U'.card : ℝ)))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

private theorem isDense_of_half_subset {n b : ℕ} (hb : (100 : ℝ) ≤ (b : ℝ))
    (J : Finset (Fin n)) {U U' : Finset (Fin n → BitString b)} (hsub : U' ⊆ U)
    (hU : U.Nonempty) (hU' : U'.Nonempty) (hhalf : (U.card : ℝ) / 2 ≤ (U'.card : ℝ))
    (hdense : (unifOnCoord J U hU).IsDense (99 / 100 : ℝ)) :
    (unifOnCoord J U' hU').IsDense (98 / 100 : ℝ) := by
  intro I hIJ a
  rw [unifOnCoord_marginal]
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    exact FinDist.prob_le_one _ _
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'.card_pos
  have hratio : (U.card : ℝ) / (U'.card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hU'pos]; linarith
  have horig := hdense I hIJ a
  rw [unifOnCoord_marginal] at horig
  calc (unifOnCoord I U' hU').prob a
      ≤ ((U.card : ℝ) / (U'.card : ℝ)) * (unifOnCoord I U hU).prob a :=
        unifOnCoord_prob_subset_le I hsub hU hU' a
    _ ≤ 2 * (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ))) :=
        mul_le_mul hratio horig (FinDist.prob_nonneg _ _) (by norm_num)
    _ = (2 : ℝ) ^ ((1 : ℝ) + -((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ))) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (-((98 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hI1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hIne
        nlinarith

/-- Potential `Δ(U, V, J) = 2 b |J| - H_∞(X_J) - H_∞(Y_J)` (`contents/construct.tex:131`). -/
private noncomputable def potential {n b : ℕ} (J : Finset (Fin n))
    (U V : Finset (Fin n → BitString b)) (hU : U.Nonempty) (hV : V.Nonempty) : ℝ :=
  2 * (b : ℝ) * (J.card : ℝ) - (unifOnCoord J U hU).minEntropy - (unifOnCoord J V hV).minEntropy

private theorem potential_nonneg {n b : ℕ} (J : Finset (Fin n))
    (U V : Finset (Fin n → BitString b)) (hU : U.Nonempty) (hV : V.Nonempty) :
    0 ≤ potential J U V hU hV := by
  have hcard : Real.logb 2 (Fintype.card (J → BitString b) : ℝ) = (b : ℝ) * (J.card : ℝ) := by
    have h1 : Fintype.card (J → BitString b) = 2 ^ (b * J.card) := by
      simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
    rw [h1, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul]
  have h1 := (unifOnCoord J U hU).minEntropy_le_logb_card
  have h2 := (unifOnCoord J V hV).minEntropy_le_logb_card
  rw [hcard] at h1 h2
  unfold potential
  linarith

private theorem potential_univ_eq_zero (n b : ℕ) :
    potential (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n → BitString b))
      (Finset.univ : Finset (Fin n → BitString b)) Finset.univ_nonempty
      Finset.univ_nonempty = 0 := by
  have hge := potential_nonneg (Finset.univ : Finset (Fin n))
    (Finset.univ : Finset (Fin n → BitString b)) Finset.univ
    Finset.univ_nonempty Finset.univ_nonempty
  have hH : (b : ℝ) * (n : ℝ) ≤
      (unifOnCoord (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Fin n → BitString b)) Finset.univ_nonempty).minEntropy := by
    rw [FinDist.le_minEntropy_iff]
    intro a
    rw [unifOnCoord_prob]
    have huniq : ((Finset.univ : Finset (Fin n → BitString b)).filter
        fun x => (fun i : (Finset.univ : Finset (Fin n)) => x i.1) = a).card = 1 := by
      have heq : ((Finset.univ : Finset (Fin n → BitString b)).filter
          fun x => (fun i : (Finset.univ : Finset (Fin n)) => x i.1) = a) =
          {fun i => a ⟨i, Finset.mem_univ i⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx; funext i; exact congrFun hx ⟨i, Finset.mem_univ i⟩
        · rintro rfl; funext i; rfl
      rw [heq, Finset.card_singleton]
    have htot : (Finset.univ : Finset (Fin n → BitString b)).card = 2 ^ (b * n) := by
      simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
    rw [huniq, htot, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div,
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  unfold potential at hge ⊢
  simp only [Finset.card_univ, Fintype.card_fin] at hge ⊢
  linarith

/-- If every `x ∈ U` agrees on `I`, then projecting from `J` to `J \ I` preserves min-entropy. -/
private theorem minEntropy_sdiff_eq_of_const {n b : ℕ} {J I : Finset (Fin n)}
    {U : Finset (Fin n → BitString b)} (hU : U.Nonempty) (α : I → BitString b)
    (hconst : ∀ x ∈ U, (fun i : I => x i.1) = α) :
    (unifOnCoord (J \ I) U hU).minEntropy = (unifOnCoord J U hU).minEntropy := by
  have hle1 : (unifOnCoord (J \ I) U hU).minEntropy ≤ (unifOnCoord J U hU).minEntropy := by
    rw [FinDist.le_minEntropy_iff]
    intro γ
    have hle := (FinDist.le_minEntropy_iff (unifOnCoord (J \ I) U hU) _).mp le_rfl
      (FinDist.restrictVec Finset.sdiff_subset γ)
    refine le_trans ?_ hle
    rw [unifOnCoord_prob, unifOnCoord_prob]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ fun x hx => hx) |>.trans
      (Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, funext fun i => congrFun hx.2 ⟨i.1, Finset.sdiff_subset i.2⟩⟩)
  have hle2 : (unifOnCoord J U hU).minEntropy ≤ (unifOnCoord (J \ I) U hU).minEntropy := by
    rw [FinDist.le_minEntropy_iff]
    intro β
    let γ : J → BitString b := fun j =>
      if hj : j.1 ∈ I then α ⟨j.1, hj⟩ else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
    have hle := (FinDist.le_minEntropy_iff (unifOnCoord J U hU) _).mp le_rfl γ
    refine le_trans (le_of_eq ?_) hle
    rw [unifOnCoord_prob, unifOnCoord_prob]
    congr 2
    refine congrArg Finset.card (by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hxβ⟩
        refine ⟨hxU, funext fun j => ?_⟩
        dsimp only [γ]
        split_ifs with hj
        · exact congrFun (hconst x hxU) ⟨j.1, hj⟩
        · exact congrFun hxβ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
      · rintro ⟨hxU, hxγ⟩
        refine ⟨hxU, funext fun j => ?_⟩
        have hjI : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
        have h := congrFun hxγ ⟨j.1, Finset.sdiff_subset j.2⟩
        simpa [γ, hjI] using h)
  exact le_antisymm hle1 hle2

/-- Dropping `I ⊆ J` reduces min-entropy by at most `b * |I|`. -/
private theorem minEntropy_sub_sdiff_le {n b : ℕ} {J I : Finset (Fin n)} (hIJ : I ⊆ J)
    {V : Finset (Fin n → BitString b)} (hV : V.Nonempty) :
    (unifOnCoord J V hV).minEntropy - (unifOnCoord (J \ I) V hV).minEntropy ≤
      (b : ℝ) * (I.card : ℝ) := by
  suffices h : (unifOnCoord J V hV).minEntropy - (b : ℝ) * (I.card : ℝ) ≤
      (unifOnCoord (J \ I) V hV).minEntropy by linarith
  rw [FinDist.le_minEntropy_iff]
  intro β
  rw [← unifOnCoord_marginal (Finset.sdiff_subset (s := J) (t := I)), FinDist.marginal_prob]
  have hfiber_card :
      (Finset.univ.filter fun γ : J → BitString b =>
        FinDist.restrictVec (Finset.sdiff_subset (s := J) (t := I)) γ = β).card =
      2 ^ (b * I.card) := by
    let eqv : {γ : J → BitString b //
        FinDist.restrictVec (Finset.sdiff_subset (s := J) (t := I)) γ = β} ≃
        (I → BitString b) :=
      { toFun := fun γ i => γ.1 ⟨i.1, hIJ i.2⟩
        invFun := fun a =>
          ⟨fun j => if hj : j.1 ∈ I then a ⟨j.1, hj⟩
            else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩,
           by funext j; simp [FinDist.restrictVec_apply, (Finset.mem_sdiff.mp j.2).2]⟩
        left_inv := fun ⟨γ, hγ⟩ => by
          apply Subtype.ext; funext j
          by_cases hj : j.1 ∈ I
          · simp [hj]
          · simp only [hj, ↓reduceDIte]
            exact (congrFun hγ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩).symm
        right_inv := fun a => by funext i; simp [i.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv]
    simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
  calc ∑ γ with FinDist.restrictVec Finset.sdiff_subset γ = β, (unifOnCoord J V hV).prob γ
      ≤ ∑ γ with FinDist.restrictVec Finset.sdiff_subset γ = β,
          (2 : ℝ) ^ (-(unifOnCoord J V hV).minEntropy) :=
        Finset.sum_le_sum fun γ _ => (FinDist.le_minEntropy_iff _ _).mp le_rfl γ
    _ = (2 : ℝ) ^ (b * I.card) * (2 : ℝ) ^ (-(unifOnCoord J V hV).minEntropy) := by
        rw [Finset.sum_const, hfiber_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (-((unifOnCoord J V hV).minEntropy - (b : ℝ) * (I.card : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
        congr 1; ring

/-- Elementary bound `Real.logb 2 (n / (n - 1)) ≤ 2 / n` for `n ≥ 4`. -/
private theorem logb_div_sub_one_le {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 / (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h1 : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos
      (div_pos (by linarith) hn1 : (0 : ℝ) < (n : ℝ) / ((n : ℝ) - 1))
    have hsub : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by field_simp [hn1.ne']; ring
    linarith
  have h2 : 1 / ((n : ℝ) - 1) ≤ (4 / 3 : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hn1 (by linarith)]
    linarith
  have h3 : (4 / 3 : ℝ) / (n : ℝ) ≤ 2 / (n : ℝ) * Real.log 2 := by
    have hlog2' : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlog2' (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
    have heq : (4 / 3 : ℝ) / (n : ℝ) = 2 / (n : ℝ) * (2 / 3) := by ring
    linarith
  linarith

/-- Conditional distribution of `unifOnCoord J U hU` given `X_I = α` matches `unifOnCoord` on
`U'' = {x ∈ U | x_I = α}`. -/
private theorem unifOnCoord_filter_eq_cond {n b : ℕ} {J I : Finset (Fin n)} (hIJ : I ⊆ J)
    {U : Finset (Fin n → BitString b)} (hU : U.Nonempty) (α : I → BitString b)
    (hαpos : 0 < ((unifOnCoord J U hU).marginal hIJ).prob α) :
    let U'' := U.filter fun x => (fun i : I => x i.1) = α
    ∃ hU'' : U''.Nonempty,
      (U''.card : ℝ) = (U.card : ℝ) * ((unifOnCoord J U hU).marginal hIJ).prob α ∧
      unifOnCoord (J \ I) U'' hU'' =
        ((unifOnCoord J U hU).cond (FinDist.restrictVec hIJ) α hαpos).marginal
          Finset.sdiff_subset := by
  intro U''
  have hprob : ((unifOnCoord J U hU).marginal hIJ).prob α = (U''.card : ℝ) / (U.card : ℝ) := by
    rw [unifOnCoord_marginal, unifOnCoord_prob]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hcard_eq : (U''.card : ℝ) = (U.card : ℝ) * ((unifOnCoord J U hU).marginal hIJ).prob α := by
    rw [hprob]; field_simp [hUpos.ne']
  have hU'' : U''.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hprob
    linarith
  refine ⟨hU'', hcard_eq, ?_⟩
  ext β
  rw [unifOnCoord_prob, FinDist.marginal_prob]
  have hsum :
      (∑ x : J → BitString b with FinDist.restrictVec Finset.sdiff_subset x = β,
        ((unifOnCoord J U hU).cond (FinDist.restrictVec hIJ) α hαpos).prob x) =
      (∑ x : J → BitString b with
          FinDist.restrictVec Finset.sdiff_subset x = β ∧ FinDist.restrictVec hIJ x = α,
          (unifOnCoord J U hU).prob x) / ((unifOnCoord J U hU).marginal hIJ).prob α := by
    rw [Finset.sum_div, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcp := FinDist.cond_prob (unifOnCoord J U hU) (FinDist.restrictVec hIJ) α hαpos x
    have hden : ((unifOnCoord J U hU).map (FinDist.restrictVec hIJ)).prob α =
        ((unifOnCoord J U hU).marginal hIJ).prob α := rfl
    rw [hden] at hcp
    by_cases h1 : FinDist.restrictVec Finset.sdiff_subset x = β <;>
      by_cases h2 : FinDist.restrictVec hIJ x = α <;> simp [h1, h2, hcp]
  rw [hsum]
  -- Count `U''` elements projecting to `β` on `J \ I`.
  let γ : J → BitString b := fun j =>
    if hj : j.1 ∈ I then α ⟨j.1, hj⟩ else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
  have huniq :
      (Finset.univ.filter fun x : J → BitString b =>
        FinDist.restrictVec Finset.sdiff_subset x = β ∧ FinDist.restrictVec hIJ x = α) = {γ} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hβx, hαx⟩
      funext j; dsimp only [γ]
      split_ifs with hj
      · exact congrFun hαx ⟨j.1, hj⟩
      · exact congrFun hβx ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
    · rintro rfl
      refine ⟨funext fun j => ?_, funext fun i => ?_⟩
      · simp [FinDist.restrictVec_apply, γ, (Finset.mem_sdiff.mp j.2).2]
      · simp [FinDist.restrictVec_apply, γ, i.2]
  rw [huniq, Finset.sum_singleton, unifOnCoord_prob, hprob]
  have hfilteq : (U''.filter fun x => (fun i : ↥(J \ I) => x i.1) = β) =
      (U.filter fun x => (fun j : J => x j.1) = γ) := by
    ext x
    simp only [U'', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxU, hxα⟩, hxβ⟩
      refine ⟨hxU, funext fun j => ?_⟩
      dsimp only [γ]
      split_ifs with hj
      · exact congrFun hxα ⟨j.1, hj⟩
      · exact congrFun hxβ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
    · rintro ⟨hxU, hxγ⟩
      refine ⟨⟨hxU, funext fun i => ?_⟩, funext fun j => ?_⟩
      · have h := congrFun hxγ ⟨i.1, hIJ i.2⟩; simpa [γ, i.2] using h
      · have hjI : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
        have h := congrFun hxγ ⟨j.1, Finset.sdiff_subset j.2⟩; simpa [γ, hjI] using h
  rw [hfilteq]
  exact (div_div_div_cancel_right₀ hUpos.ne' _ _).symm

/-- Conditional distribution of `unifOnCoord J V hV` given `G^I(α, Y_I) = z_I` matches
`unifOnCoord` on `V' = {y ∈ V | G^I(α, y_I) = z_I}`. -/
private theorem unifOnCoord_gadget_filter_eq_cond {n b : ℕ} {J I : Finset (Fin n)} (hIJ : I ⊆ J)
    {V : Finset (Fin n → BitString b)} (hV : V.Nonempty)
    (α : J → BitString b) (zI : I → Bool)
    (hpos : 0 < gadgetEventProb hIJ (unifOnCoord J V hV) α zI) :
    let V' := V.filter fun y =>
      ipGadgetOn I (FinDist.restrictVec hIJ α) (fun i : I => y i.1) = zI
    ∃ hV' : V'.Nonempty,
      (V'.card : ℝ) = (V.card : ℝ) * gadgetEventProb hIJ (unifOnCoord J V hV) α zI ∧
      unifOnCoord (J \ I) V' hV' =
        ((unifOnCoord J V hV).cond
          (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y))
          zI hpos).marginal Finset.sdiff_subset := by
  intro V'
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hprob : gadgetEventProb hIJ (unifOnCoord J V hV) α zI = (V'.card : ℝ) / (V.card : ℝ) := by
    rw [gadgetEventProb_eq_map, FinDist.map_prob]
    calc ∑ y : J → BitString b with
            ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = zI,
            (unifOnCoord J V hV).prob y
        = ∑ y : J → BitString b,
            (unifOnCoord J V hV).prob y *
              (if ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = zI
                then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      _ = ∑ v : Fin n → BitString b,
            (FinDist.uniformOfFinset V hV).prob v *
              (if ipGadgetOn I (FinDist.restrictVec hIJ α) (fun i : I => v i.1) = zI
                then (1 : ℝ) else 0) := by
          exact FinDist.sum_map_mul (FinDist.uniformOfFinset V hV) (fun v (i : J) => v i.1) _
      _ = (V'.card : ℝ) / (V.card : ℝ) := by
          simp only [FinDist.uniformOfFinset_prob, V']
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
            ← Finset.univ_inter V, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v ∈ V <;>
            by_cases hg : ipGadgetOn I (FinDist.restrictVec hIJ α) (fun i : I => v i.1) = zI <;>
            simp [hv, hg]
  have hcard_eq : (V'.card : ℝ) =
      (V.card : ℝ) * gadgetEventProb hIJ (unifOnCoord J V hV) α zI := by
    rw [hprob]; field_simp [hVpos.ne']
  have hV' : V'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hprob
    linarith
  refine ⟨hV', hcard_eq, ?_⟩
  ext β
  rw [unifOnCoord_prob, FinDist.marginal_prob]
  have hsum :
      (∑ y : J → BitString b with FinDist.restrictVec Finset.sdiff_subset y = β,
        ((unifOnCoord J V hV).cond (fun y =>
          ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y)) zI hpos).prob y) =
      (∑ y : J → BitString b, (unifOnCoord J V hV).prob y *
        (if FinDist.restrictVec Finset.sdiff_subset y = β ∧
            ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = zI
          then (1 : ℝ) else 0)) / gadgetEventProb hIJ (unifOnCoord J V hV) α zI := by
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcp := FinDist.cond_prob (unifOnCoord J V hV)
      (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y)) zI hpos y
    rw [← gadgetEventProb_eq_map] at hcp
    by_cases h1 : FinDist.restrictVec Finset.sdiff_subset y = β <;>
      by_cases h2 : ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = zI <;>
      simp [h1, h2, hcp]
  rw [hsum]
  conv_rhs =>
    lhs
    rw [unifOnCoord, FinDist.sum_map_mul]
  have hnum :
      (∑ v : Fin n → BitString b, (FinDist.uniformOfFinset V hV).prob v *
        if FinDist.restrictVec Finset.sdiff_subset (fun i : J => v i.1) = β ∧
            ipGadgetOn I (FinDist.restrictVec hIJ α)
              (FinDist.restrictVec hIJ (fun i : J => v i.1)) = zI
          then (1 : ℝ) else 0) =
      ((V'.filter fun v => (fun i : ↥(J \ I) => v i.1) = β).card : ℝ) / (V.card : ℝ) := by
    simp only [FinDist.uniformOfFinset_prob, V']
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Finset.sum_filter,
      ← Finset.univ_inter V, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1eq : (FinDist.restrictVec Finset.sdiff_subset (fun i : J => v i.1) = β) ↔
        ((fun i : ↥(J \ I) => v i.1) = β) := Iff.rfl
    have h2eq : (ipGadgetOn I (FinDist.restrictVec hIJ α)
          (FinDist.restrictVec hIJ (fun i : J => v i.1)) = zI) ↔
        (ipGadgetOn I (FinDist.restrictVec hIJ α) (fun i : I => v i.1) = zI) := Iff.rfl
    simp only [h1eq, h2eq]
    by_cases hv : v ∈ V <;>
      by_cases h1 : (fun i : ↥(J \ I) => v i.1) = β <;>
      by_cases h2 : ipGadgetOn I (FinDist.restrictVec hIJ α) (fun i : I => v i.1) = zI <;>
      simp [hv, h1, h2]
  rw [hnum, hprob]
  exact (div_div_div_cancel_right₀ hVpos.ne' _ _).symm

/-! ### Decision-tree grafting helpers -/

private theorem queries_graft {ι β : Type*} [DecidableEq ι] (l : List ι)
    (k : (ι → Bool) → DecisionTree ι β) (a x : ι → Bool) :
    (DecisionTree.graft l k a).queries x =
      l.toFinset ∪ (k fun j => if j ∈ l then x j else a j).queries x := by
  induction l generalizing a with
  | nil => simp [DecisionTree.graft_nil]
  | cons i l ih =>
    rw [DecisionTree.graft_cons, DecisionTree.queries_node]
    have hupd : (fun j => if j ∈ l then x j else Function.update a i (x i) j) =
        fun j => if j ∈ i :: l then x j else a j := by
      funext j
      by_cases hjl : j ∈ l
      · simp [hjl]
      · by_cases hji : j = i
        · subst hji; simp [hjl]
        · simp [hjl, hji]
    cases hxi : x i <;>
      simp only [Bool.cond_false, Bool.cond_true, ih, hxi ▸ hupd, List.toFinset_cons,
        Finset.insert_union]

/-! ### While-loop restoration (`alg:construct_rectangle`, lines 19–30) -/

/-- State of the rectangle construction algorithm at any loop boundary. -/
private structure RectState (n b : ℕ) where
  J : Finset (Fin n)
  U : Finset (Fin n → BitString b)
  V : Finset (Fin n → BitString b)
  hU : U.Nonempty
  hV : V.Nonempty

/-- One-sided bad-value removal + maximal-violation extraction when `U` is `0.44`-dense, `V` is
`0.99`-dense, and `U` is not `0.99`-dense. Either removing `0.44`-bad values already restores
`0.99`-density (returning `.inl U'`), or we get a nonempty subset `I ⊆ J`, a dense witness
`α : I → BitString b`, and `U'' ⊆ U'` (`0.99`-dense on `J \ I`) such that for EVERY `zI : I → Bool`
the filtered `V'` is `0.44`-dense on `J \ I` and satisfies the sharp potential decrease. -/
private theorem while_one_side {n b : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (J : Finset (Fin n))
    (U V : Finset (Fin n → BitString b)) (hU : U.Nonempty) (hV : V.Nonempty)
    (hU44 : (unifOnCoord J U hU).IsDense (44 / 100 : ℝ))
    (hV99 : (unifOnCoord J V hV).IsDense (99 / 100 : ℝ)) :
    (∃ (U' : Finset (Fin n → BitString b)) (hU' : U'.Nonempty),
      U' ⊆ U ∧
      (unifOnCoord J U' hU').IsDense (99 / 100 : ℝ) ∧
      potential J U' V hU' hV ≤ potential J U V hU hV + 2 / (n : ℝ)) ∨
    (∃ (I : Finset (Fin n)) (_hIJ : I ⊆ J) (_hIne : I.Nonempty)
       (U'' : Finset (Fin n → BitString b)) (hU'' : U''.Nonempty)
       (α : I → BitString b),
      U'' ⊆ U ∧
      (∀ x ∈ U'', (fun i : I => x i.1) = α) ∧
      (unifOnCoord (J \ I) U'' hU'').IsDense (99 / 100 : ℝ) ∧
      ∀ zI : I → Bool,
        ∃ (V' : Finset (Fin n → BitString b)) (hV' : V'.Nonempty),
          V' ⊆ V ∧
          (∀ y ∈ V', ipGadgetOn I α (fun i : I => y i.1) = zI) ∧
          (unifOnCoord (J \ I) V' hV').IsDense (44 / 100 : ℝ) ∧
          potential (J \ I) U'' V' hU'' hV' ≤
            potential J U V hU hV -
              (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * (I.card : ℝ)) := by
  classical
  have hn1024 : 1024 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : ((2 ^ 21 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb420 : (420 : ℝ) ≤ (b : ℝ) := by
    have hlog21 : (21 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (21 : ℝ) = ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      linarith
    linarith
  -- Step 1: Remove `0.44`-bad values from `U` to obtain `U'`.
  let U' : Finset (Fin n → BitString b) :=
    U.filter fun x => ¬IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) (fun i : J => x i.1)
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
  -- Bound the fraction of bad elements via `few_bad_value`.
  have hbad_frac : ((U.card : ℝ) - (U'.card : ℝ)) / (U.card : ℝ) ≤ (n : ℝ)⁻¹ := by
    have hfb := few_bad_value (n := n) (J := J)
      ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n))
      hn1024 hb hU44 hV99 (by norm_num) (by norm_num)
    rw [FinDist.probEvent_eq_sum] at hfb
    have heq : (∑ a : J → BitString b with IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) a,
        (unifOnCoord J U hU).prob a) = ((U.card : ℝ) - (U'.card : ℝ)) / (U.card : ℝ) := by
      calc _ = ∑ a : J → BitString b, (unifOnCoord J U hU).prob a *
                (if IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) a then (1 : ℝ) else 0) := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        _ = ∑ x : Fin n → BitString b, (FinDist.uniformOfFinset U hU).prob x *
              (if IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) (fun i : J => x i.1)
                then (1 : ℝ) else 0) :=
              FinDist.sum_map_mul (FinDist.uniformOfFinset U hU) (fun x (i : J) => x i.1) _
        _ = ((U.filter fun x => IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV)
              (fun i : J => x i.1)).card : ℝ) / (U.card : ℝ) := by
              simp only [FinDist.uniformOfFinset_prob]
              rw [div_eq_mul_inv _ (U.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const,
                Finset.sum_filter, ← Finset.univ_inter U, ← Finset.sum_ite_mem]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ U <;>
                by_cases hbad :
                    IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) (fun i : J => x i.1) <;>
                simp [hx, hbad]
        _ = ((U.card : ℝ) - (U'.card : ℝ)) / (U.card : ℝ) := by
              congr 1
              have hsplit := Finset.card_filter_add_card_filter_not
                (s := U) (p := fun x => IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV)
                  (fun i : J => x i.1))
              have hcast : ((U.filter fun x => IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV)
                  (fun i : J => x i.1)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
                exact_mod_cast hsplit
              linarith
    exact heq ▸ hfb
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hU'_size : (U.card : ℝ) * (1 - (n : ℝ)⁻¹) ≤ (U'.card : ℝ) := by
    rw [div_le_iff₀ hUpos] at hbad_frac
    nlinarith
  have hU' : U'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hU'_size
    have h1n : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    nlinarith
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'.card_pos
  have hratio_U' : (U.card : ℝ) / (U'.card : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hU'pos hn1]
    have h1 : (1 - (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) - 1 := by field_simp [hn_pos.ne']
    nlinarith
  have hpot_U' : potential J U' V hU' hV ≤ potential J U V hU hV + 2 / (n : ℝ) := by
    have hmin := minEntropy_subset_ge J hU'_sub hU hU'
    have hlog : Real.logb 2 ((U.card : ℝ) / (U'.card : ℝ)) ≤ 2 / (n : ℝ) :=
      (Real.logb_le_logb_of_le (by norm_num) (div_pos hUpos hU'pos) hratio_U').trans
        (logb_div_sub_one_le (by omega))
    unfold potential
    linarith
  -- Step 2: Check whether `X'_J` is already `0.99`-dense!
  by_cases hU'99 : (unifOnCoord J U' hU').IsDense (99 / 100 : ℝ)
  · exact Or.inl ⟨U', hU', hU'_sub, hU'99, hpot_U'⟩
  -- Otherwise pick a maximal violating subset `I ⊆ J`.
  right
  let viol : Finset (Finset (Fin n)) :=
    J.powerset.filter fun I =>
      ∃ hIJ : I ⊆ J, ∃ α : I → BitString b,
        (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ))) <
          ((unifOnCoord J U' hU').marginal hIJ).prob α
  have hviol_ne : viol.Nonempty := by
    rw [FinDist.isDense_iff] at hU'99
    push Not at hU'99
    obtain ⟨I, hIJ, α, hlt⟩ := hU'99
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIJ, hIJ, α, hlt⟩⟩
  obtain ⟨I, hIviol, hImax⟩ := Finset.exists_max_image viol Finset.card hviol_ne
  obtain ⟨hIJ, α, hα⟩ := (Finset.mem_filter.mp hIviol).2
  have hIne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero] at hα
    linarith [FinDist.prob_le_one ((unifOnCoord J U' hU').marginal hIJ) α]
  have hmax : ∀ (I' : Finset (Fin n)) (hI'J : I' ⊆ J), I ⊂ I' →
      ∀ γ : I' → BitString b,
        ((unifOnCoord J U' hU').marginal hI'J).prob γ ≤
          (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * (I'.card : ℝ))) := by
    intro I' hI'J hss γ
    by_contra hlt; push Not at hlt
    have hI'mem : I' ∈ viol :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI'J, hI'J, γ, hlt⟩
    have hle := hImax I' hI'mem
    have hlt_card := Finset.card_lt_card hss
    omega
  have hαpos : 0 < ((unifOnCoord J U' hU').marginal hIJ).prob α := lt_trans (by positivity) hα
  obtain ⟨hU'', hU''_card, hU''_cond⟩ := unifOnCoord_filter_eq_cond hIJ hU' α hαpos
  let U'' := U'.filter fun x => (fun i : I => x i.1) = α
  have hU''_sub_U' : U'' ⊆ U' := Finset.filter_subset _ U'
  have hU''_sub_U : U'' ⊆ U := hU''_sub_U'.trans hU'_sub
  have hU''_const : ∀ x ∈ U'', (fun i : I => x i.1) = α := fun x hx => (Finset.mem_filter.mp hx).2
  have hU''_dense : (unifOnCoord (J \ I) U'' hU'').IsDense (99 / 100 : ℝ) := by
    rw [hU''_cond]
    exact restore_density hIJ (unifOnCoord J U' hU') hmax hα
  -- Pick a witness `x₀ ∈ U''` so `(x₀)_J` is not `0.44`-bad for `Y_J` and restricts to `α`.
  have ⟨x₀, hx₀U''⟩ := hU''
  have hx₀_not_bad : ¬IsBadValue (44 / 100 : ℝ) (unifOnCoord J V hV) (fun i : J => x₀ i.1) :=
    (Finset.mem_filter.mp (hU''_sub_U' hx₀U'')).2
  have hx₀_res : FinDist.restrictVec hIJ (fun i : J => x₀ i.1) = α := hU''_const x₀ hx₀U''
  -- Entropy loss from `U' → U''`: `≤ 0.99 b |I|`.
  have hloss_U'' : (unifOnCoord J U' hU').minEntropy - (unifOnCoord J U'' hU'').minEntropy ≤
      (99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
    have hmin := minEntropy_subset_ge J hU''_sub_U' hU' hU''
    have hratio : (U'.card : ℝ) / (U''.card : ℝ) ≤
        (2 : ℝ) ^ ((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ)) := by
      rw [hU''_card, div_mul_eq_div_div, div_self hU'pos.ne', one_div,
        inv_le_comm₀ hαpos (by positivity), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact hα.le
    have hlog : Real.logb 2 ((U'.card : ℝ) / (U''.card : ℝ)) ≤
        (99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
      calc Real.logb 2 ((U'.card : ℝ) / (U''.card : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ ((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num)
              (div_pos hU'pos (Nat.cast_pos.mpr hU''.card_pos)) hratio
        _ = (99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  refine ⟨I, hIJ, hIne, U'', hU'', α, hU''_sub_U, hU''_const, hU''_dense, fun zI => ?_⟩
  -- For any `zI : I → Bool`, non-badness of `(x₀)_J` gives `Pr[G^I(α, Y_I) = zI] ≥ 2^(-(|I|+1))`
  -- and `0.44`-density of `V'`.
  have hprob_ge : (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ≤
      gadgetEventProb hIJ (unifOnCoord J V hV) (fun i : J => x₀ i.1) zI := by
    by_contra hlt; push Not at hlt
    exact hx₀_not_bad ⟨I, hIJ, zI, Or.inl hlt⟩
  have hpos_zI : 0 < gadgetEventProb hIJ (unifOnCoord J V hV) (fun i : J => x₀ i.1) zI :=
    lt_of_lt_of_le (by positivity) hprob_ge
  have hV'_dense_cond :
      (((unifOnCoord J V hV).cond
        (fun y => ipGadgetOn I (FinDist.restrictVec hIJ (fun i : J => x₀ i.1))
          (FinDist.restrictVec hIJ y)) zI hpos_zI).marginal
        (Finset.sdiff_subset (s := J) (t := I))).IsDense (44 / 100 : ℝ) := by
    by_contra hnd
    exact hx₀_not_bad ⟨I, hIJ, zI, Or.inr ⟨hpos_zI, hnd⟩⟩
  obtain ⟨hV', hV'_card, hV'_cond⟩ :=
    unifOnCoord_gadget_filter_eq_cond hIJ hV (fun i : J => x₀ i.1) zI hpos_zI
  let V' := V.filter fun y =>
    ipGadgetOn I (FinDist.restrictVec hIJ (fun i : J => x₀ i.1)) (fun i : I => y i.1) = zI
  have hV'_sub : V' ⊆ V := Finset.filter_subset _ V
  have hV'_gad : ∀ y ∈ V', ipGadgetOn I α (fun i : I => y i.1) = zI := fun y hy => by
    rw [← hx₀_res]; exact (Finset.mem_filter.mp hy).2
  have hV'_dense : (unifOnCoord (J \ I) V' hV').IsDense (44 / 100 : ℝ) := by
    rw [hV'_cond]; exact hV'_dense_cond
  -- Entropy loss from `V → V'`: `≤ |I| + 1`.
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hV'pos : (0 : ℝ) < (V'.card : ℝ) := Nat.cast_pos.mpr hV'.card_pos
  have hloss_V' : (unifOnCoord J V hV).minEntropy - (unifOnCoord J V' hV').minEntropy ≤
      (I.card : ℝ) + 1 := by
    have hmin := minEntropy_subset_ge J hV'_sub hV hV'
    have hratio : (V.card : ℝ) / (V'.card : ℝ) ≤ (2 : ℝ) ^ ((I.card : ℝ) + 1) := by
      rw [hV'_card, div_mul_eq_div_div, div_self hVpos.ne', one_div,
        inv_le_comm₀ hpos_zI (by positivity), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact hprob_ge
    have hlog : Real.logb 2 ((V.card : ℝ) / (V'.card : ℝ)) ≤ (I.card : ℝ) + 1 := by
      calc Real.logb 2 ((V.card : ℝ) / (V'.card : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ ((I.card : ℝ) + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos hVpos hV'pos) hratio
        _ = (I.card : ℝ) + 1 := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  -- Combine all potential changes for `J \ I`.
  have hU''_drop :
      (unifOnCoord (J \ I) U'' hU'').minEntropy = (unifOnCoord J U'' hU'').minEntropy :=
    minEntropy_sdiff_eq_of_const hU'' α hU''_const
  have hV'_drop : (unifOnCoord J V' hV').minEntropy - (unifOnCoord (J \ I) V' hV').minEntropy ≤
      (b : ℝ) * (I.card : ℝ) := minEntropy_sub_sdiff_le hIJ hV'
  have hcard_sdiff : ((J \ I).card : ℝ) = (J.card : ℝ) - (I.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hIJ
    have hcast : ((J \ I).card : ℝ) + (I.card : ℝ) = (J.card : ℝ) := by exact_mod_cast this
    linarith
  refine ⟨V', hV', hV'_sub, hV'_gad, hV'_dense, ?_⟩
  have hpot_step :
      potential (J \ I) U'' V' hU'' hV' ≤
        potential J U' V hU' hV + ((99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ)) +
          ((I.card : ℝ) + 1) - (b : ℝ) * (I.card : ℝ) := by
    unfold potential
    rw [hcard_sdiff, hU''_drop]
    linarith
  have hI1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hIne
  have h2n : 2 / (n : ℝ) ≤ (1 / 100000 : ℝ) := by
    have hn200k : (200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 200000 ≤ n by omega)
    rw [div_le_iff₀ hn_pos]; linarith
  have harith :
      2 / (n : ℝ) + (99 / 100 : ℝ) * (b : ℝ) * (I.card : ℝ) + ((I.card : ℝ) + 1) -
        (b : ℝ) * (I.card : ℝ) ≤
      -((5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * (I.card : ℝ)) := by
    have hb_ge : (420 : ℝ) * (I.card : ℝ) ≤ (b : ℝ) * (I.card : ℝ) := by nlinarith
    have hcoeff : (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) ≤ 501 / 100000 := by linarith
    have hmul : (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * ((b : ℝ) * (I.card : ℝ)) ≤
        (501 / 100000 : ℝ) * ((b : ℝ) * (I.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    nlinarith
  linarith

private theorem union_sdiff_eq_sdiff {α : Type*} [DecidableEq α] {J I S : Finset α}
    (hIJ : I ⊆ J) (hS : S ⊆ J \ I) : I ∪ ((J \ I) \ S) = J \ S := by
  ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hi | ⟨⟨hiJ, _⟩, hiS⟩)
    · exact ⟨hIJ hi, fun h => (Finset.mem_sdiff.mp (hS h)).2 hi⟩
    · exact ⟨hiJ, hiS⟩
  · rintro ⟨hiJ, hiS⟩
    by_cases hi : i ∈ I
    · exact Or.inl hi
    · exact Or.inr ⟨⟨hiJ, hi⟩, hiS⟩

private theorem card_sdiff_split {α : Type*} [DecidableEq α] {J I S : Finset α}
    (hIJ : I ⊆ J) (hS : S ⊆ J \ I) :
    ((J \ S).card : ℝ) = (I.card : ℝ) + (((J \ I) \ S).card : ℝ) := by
  have hdisj : Disjoint I ((J \ I) \ S) :=
    Finset.disjoint_left.mpr fun _ hi h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 hi
  rw [← union_sdiff_eq_sdiff hIJ hS, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

/-- Symmetric while-loop closure: starting from `(J, U, V)` where either `(0.44, 0.99)`-dense or
`(0.99, 0.44)`-dense, constructs a decision tree querying only coordinates in `J` whose every leaf
reaches a `(0.99, 0.99)`-dense sub-rectangle `(J', U', V')` consistent with the query answers on
`J \ J'` and satisfying the potential inequality
`Δ(U', V', J') ≤ Δ(U, V, J) + 2/n - 0.005 (1 + 2/n) b |J \ J'|`. -/
private theorem restore_both_dense_tree {n b : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) :
    ∀ (k : ℕ) (J : Finset (Fin n)), J.card ≤ k →
      ∀ (U V : Finset (Fin n → BitString b)) (hU : U.Nonempty) (hV : V.Nonempty),
      (((unifOnCoord J U hU).IsDense (44 / 100 : ℝ) ∧
        (unifOnCoord J V hV).IsDense (99 / 100 : ℝ)) ∨
       ((unifOnCoord J U hU).IsDense (99 / 100 : ℝ) ∧
        (unifOnCoord J V hV).IsDense (44 / 100 : ℝ))) →
      ∃ T : DecisionTree (Fin n) (RectState n b),
        ∀ z : BitString n,
          let st := T.eval z
          st.J ⊆ J ∧
          T.queries z = J \ st.J ∧
          st.U ⊆ U ∧
          st.V ⊆ V ∧
          (∀ x ∈ st.U, ∀ y ∈ st.V, ∀ i ∈ J \ st.J, ipGadget (x i) (y i) = z i) ∧
          (unifOnCoord st.J st.U st.hU).IsDense (99 / 100 : ℝ) ∧
          (unifOnCoord st.J st.V st.hV).IsDense (99 / 100 : ℝ) ∧
          potential st.J st.U st.V st.hU st.hV ≤
            potential J U V hU hV + 2 / (n : ℝ) -
              (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * ((J \ st.J).card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro J hk U V hU hV _
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hJ0
    refine ⟨DecisionTree.leaf ⟨∅, U, V, hU, hV⟩, fun z => ?_⟩
    have hd (W : Finset (Fin n → BitString b)) (hW : W.Nonempty) :
        (unifOnCoord (∅ : Finset (Fin n)) W hW).IsDense (99 / 100 : ℝ) := by
      intro I hI a
      have hI0 : I = ∅ := Finset.subset_empty.mp hI
      subst hI0
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      exact FinDist.prob_le_one _ _
    dsimp only
    simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.sdiff_self,
      Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    refine ⟨Finset.Subset.refl _, trivial, Finset.Subset.refl _, Finset.Subset.refl _,
      fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim, hd U hU, hd V hV, ?_⟩
    have : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
    linarith
  | succ k ih =>
    intro J hk U V hU hV hinv
    -- If already both `0.99`-dense, return a leaf immediately!
    by_cases hboth :
        (unifOnCoord J U hU).IsDense (99 / 100 : ℝ) ∧
        (unifOnCoord J V hV).IsDense (99 / 100 : ℝ)
    · refine ⟨DecisionTree.leaf ⟨J, U, V, hU, hV⟩, fun z => ?_⟩
      dsimp only
      simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.sdiff_self,
        Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      refine ⟨Finset.Subset.refl _, trivial, Finset.Subset.refl _, Finset.Subset.refl _,
        fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim, hboth.1, hboth.2, ?_⟩
      have : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
      linarith
    -- Otherwise apply `while_one_side` on the non-`0.99`-dense side.
    rcases hinv with ⟨hU44, hV99⟩ | ⟨hU99, hV44⟩
    · -- Alice's side (`U`) is `0.44`-dense and Bob's (`V`) is `0.99`-dense.
      rcases while_one_side hn hb J U V hU hV hU44 hV99 with
        ⟨U', hU', hU'sub, hU'99, hpot⟩ |
        ⟨I, hIJ, hIne, U'', hU'', α, hU''sub, hU''const, hU''99, hbranch⟩
      · refine ⟨DecisionTree.leaf ⟨J, U', V, hU', hV⟩, fun z => ?_⟩
        dsimp only
        simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.sdiff_self,
          Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
        exact ⟨Finset.Subset.refl _, trivial, hU'sub, Finset.Subset.refl _,
          fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim, hU'99, hV99, hpot⟩
      · have hcard_lt : (J \ I).card ≤ k := by
          have hs := Finset.card_sdiff_add_card_eq_card hIJ
          have hpos := Finset.card_pos.mpr hIne
          omega
        -- Build subtree for each assignment `z_ext : BitString n` (depending only on `z_ext|_I`).
        have hsub_exists (z_ext : BitString n) :
            ∃ Tsub : DecisionTree (Fin n) (RectState n b),
              ∀ z : BitString n,
                (∀ i ∈ I, z i = z_ext i) →
                let st := Tsub.eval z
                st.J ⊆ J \ I ∧
                Tsub.queries z = (J \ I) \ st.J ∧
                st.U ⊆ U'' ∧
                st.V ⊆ V ∧
                (∀ x ∈ st.U, ∀ y ∈ st.V, ∀ i ∈ I, ipGadget (x i) (y i) = z i) ∧
                (∀ x ∈ st.U, ∀ y ∈ st.V, ∀ i ∈ (J \ I) \ st.J, ipGadget (x i) (y i) = z i) ∧
                (unifOnCoord st.J st.U st.hU).IsDense (99 / 100 : ℝ) ∧
                (unifOnCoord st.J st.V st.hV).IsDense (99 / 100 : ℝ) ∧
                potential st.J st.U st.V st.hU st.hV ≤
                  potential J U V hU hV + 2 / (n : ℝ) -
                    (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * ((J \ st.J).card : ℝ) := by
          obtain ⟨V', hV', hV'sub, hV'gad, hV'44, hpot1⟩ := hbranch (fun i : I => z_ext i.1)
          obtain ⟨Tsub, hTsub⟩ := ih (J \ I) hcard_lt U'' V' hU'' hV' (Or.inr ⟨hU''99, hV'44⟩)
          refine ⟨Tsub, fun z hagree => ?_⟩
          obtain ⟨hJsub, hq, hUsub, hVsub, hgad_sub, hdU, hdV, hpot2⟩ := hTsub z
          refine ⟨hJsub, hq, hUsub, hVsub.trans hV'sub, ?_, hgad_sub, hdU, hdV, ?_⟩
          · intro x hx y hy i hi
            have hxα := congrFun (hU''const x (hUsub hx)) ⟨i, hi⟩
            have hyz := congrFun (hV'gad y (hVsub hy)) ⟨i, hi⟩
            rw [ipGadgetOn_apply] at hyz
            rw [hxα, hyz, ← hagree i hi]
          · rw [card_sdiff_split hIJ hJsub]; nlinarith
        choose subTree hsubTree using hsub_exists
        let T := DecisionTree.graft I.toList subTree (fun _ => false)
        refine ⟨T, fun z => ?_⟩
        set z' : BitString n := fun j => if j ∈ I.toList then z j else false
        have hst_eq : T.eval z = (subTree z').eval z :=
          DecisionTree.eval_graft I.toList subTree (fun _ => false) z
        have hagree : ∀ i ∈ I, z i = z' i := fun i hi => by simp [z', hi]
        obtain ⟨hJsub, hq_sub, hUsub, hVsub, hgadI, hgad_rest, hdU, hdV, hpot⟩ :=
          hsubTree z' z hagree
        have hqueries : T.queries z = J \ (T.eval z).J := by
          rw [queries_graft, hst_eq]
          change I.toList.toFinset ∪ (subTree z').queries z = J \ ((subTree z').eval z).J
          rw [Finset.toList_toFinset, hq_sub, union_sdiff_eq_sdiff hIJ hJsub]
        refine ⟨hst_eq ▸ hJsub.trans Finset.sdiff_subset, hqueries,
          hst_eq ▸ hUsub.trans hU''sub, hst_eq ▸ hVsub, ?_, hst_eq ▸ hdU, hst_eq ▸ hdV,
          hst_eq ▸ hpot⟩
        intro x hx y hy i hi
        rw [hst_eq] at hx hy hi
        by_cases hiI : i ∈ I
        · exact hgadI x hx y hy i hiI
        · exact hgad_rest x hx y hy i (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hiI⟩, (Finset.mem_sdiff.mp hi).2⟩)
    · -- Symmetric case: Bob's side (`V`) is `0.44`-dense and Alice's (`U`) is `0.99`-dense.
      have hpot_swap (J' : Finset (Fin n)) (A B : Finset (Fin n → BitString b))
          (hA : A.Nonempty) (hB : B.Nonempty) :
          potential J' A B hA hB = potential J' B A hB hA := by
        unfold potential; ring
      rcases while_one_side hn hb J V U hV hU hV44 hU99 with
        ⟨V', hV', hV'sub, hV'99, hpot⟩ |
        ⟨I, hIJ, hIne, V'', hV'', β, hV''sub, hV''const, hV''99, hbranch⟩
      · refine ⟨DecisionTree.leaf ⟨J, U, V', hU, hV'⟩, fun z => ?_⟩
        dsimp only
        simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.sdiff_self,
          Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
        rw [hpot_swap J U V' hU hV', hpot_swap J U V hU hV]
        exact ⟨Finset.Subset.refl _, trivial, Finset.Subset.refl _, hV'sub,
          fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim, hU99, hV'99, hpot⟩
      · have hcard_lt : (J \ I).card ≤ k := by
          have hs := Finset.card_sdiff_add_card_eq_card hIJ
          have hpos := Finset.card_pos.mpr hIne
          omega
        have hsub_exists (z_ext : BitString n) :
            ∃ Tsub : DecisionTree (Fin n) (RectState n b),
              ∀ z : BitString n,
                (∀ i ∈ I, z i = z_ext i) →
                let st := Tsub.eval z
                st.J ⊆ J \ I ∧
                Tsub.queries z = (J \ I) \ st.J ∧
                st.U ⊆ U ∧
                st.V ⊆ V'' ∧
                (∀ x ∈ st.U, ∀ y ∈ st.V, ∀ i ∈ I, ipGadget (x i) (y i) = z i) ∧
                (∀ x ∈ st.U, ∀ y ∈ st.V, ∀ i ∈ (J \ I) \ st.J, ipGadget (x i) (y i) = z i) ∧
                (unifOnCoord st.J st.U st.hU).IsDense (99 / 100 : ℝ) ∧
                (unifOnCoord st.J st.V st.hV).IsDense (99 / 100 : ℝ) ∧
                potential st.J st.U st.V st.hU st.hV ≤
                  potential J U V hU hV + 2 / (n : ℝ) -
                    (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * ((J \ st.J).card : ℝ) := by
          obtain ⟨U', hU', hU'sub, hU'gad, hU'44, hpot1⟩ := hbranch (fun i : I => z_ext i.1)
          rw [hpot_swap (J \ I) V'' U' hV'' hU', hpot_swap J V U hV hU] at hpot1
          obtain ⟨Tsub, hTsub⟩ := ih (J \ I) hcard_lt U' V'' hU' hV'' (Or.inl ⟨hU'44, hV''99⟩)
          refine ⟨Tsub, fun z hagree => ?_⟩
          obtain ⟨hJsub, hq, hUsub, hVsub, hgad_sub, hdU, hdV, hpot2⟩ := hTsub z
          refine ⟨hJsub, hq, hUsub.trans hU'sub, hVsub, ?_, hgad_sub, hdU, hdV, ?_⟩
          · intro x hx y hy i hi
            have hyβ := congrFun (hV''const y (hVsub hy)) ⟨i, hi⟩
            have hxz := congrFun (hU'gad x (hUsub hx)) ⟨i, hi⟩
            rw [ipGadgetOn_apply] at hxz
            rw [hyβ, ipGadget_comm, hxz, ← hagree i hi]
          · rw [card_sdiff_split hIJ hJsub]; nlinarith
        choose subTree hsubTree using hsub_exists
        let T := DecisionTree.graft I.toList subTree (fun _ => false)
        refine ⟨T, fun z => ?_⟩
        set z' : BitString n := fun j => if j ∈ I.toList then z j else false
        have hst_eq : T.eval z = (subTree z').eval z :=
          DecisionTree.eval_graft I.toList subTree (fun _ => false) z
        have hagree : ∀ i ∈ I, z i = z' i := fun i hi => by simp [z', hi]
        obtain ⟨hJsub, hq_sub, hUsub, hVsub, hgadI, hgad_rest, hdU, hdV, hpot⟩ :=
          hsubTree z' z hagree
        have hqueries : T.queries z = J \ (T.eval z).J := by
          rw [queries_graft, hst_eq]
          change I.toList.toFinset ∪ (subTree z').queries z = J \ ((subTree z').eval z).J
          rw [Finset.toList_toFinset, hq_sub, union_sdiff_eq_sdiff hIJ hJsub]
        refine ⟨hst_eq ▸ hJsub.trans Finset.sdiff_subset, hqueries,
          hst_eq ▸ hUsub, hst_eq ▸ hVsub.trans hV''sub, ?_, hst_eq ▸ hdU, hst_eq ▸ hdV,
          hst_eq ▸ hpot⟩
        intro x hx y hy i hi
        rw [hst_eq] at hx hy hi
        by_cases hiI : i ∈ I
        · exact hgadI x hx y hy i hiI
        · exact hgad_rest x hx y hy i (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hiI⟩, (Finset.mem_sdiff.mp hi).2⟩)

/-! ### Full for-loop induction and Lemma 4.2 (`lem:construct_rectangle`) -/

private theorem queries_map {ι α β : Type*} [DecidableEq ι] (f : α → β)
    (t : DecisionTree ι α) (x : ι → Bool) : (t.map f).queries x = t.queries x := by
  induction t with
  | leaf _ => simp [DecisionTree.map, DecisionTree.queries_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, DecisionTree.queries_node]
    cases x i
    · simp [ih₀]
    · simp [ih₁]

/-- Helper: tree composition (`bind`) tracks `eval` and `queries` additively. -/
private def treeBind {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node i t₀ t₁, k => .node i (treeBind t₀ k) (treeBind t₁ k)

private theorem eval_treeBind {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (x : ι → Bool) : (treeBind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeBind, DecisionTree.eval_node]
    cases x i <;> simp [ih₀, ih₁]

private theorem queries_treeBind {ι α β : Type*} [DecidableEq ι] (t : DecisionTree ι α)
    (k : α → DecisionTree ι β) (x : ι → Bool) :
    (treeBind t k).queries x = t.queries x ∪ (k (t.eval x)).queries x := by
  induction t with
  | leaf a => simp [treeBind, DecisionTree.queries_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeBind, DecisionTree.queries_node, DecisionTree.eval_node]
    cases x i <;> simp [ih₀, ih₁, Finset.insert_union]

/-- Prefix-round state after simulating the first `r ≤ c` classical bits of `P`. -/
private structure PrefixState (n b r : ℕ) where
  pref : BitString r
  rect : RectState n b

/-- **Loop-invariant Proposition (`contents/construct.tex:72-75`)** across the `r` iterations of the
for-loop in Algorithm 1: after `r ≤ c` rounds, we obtain a decision tree outputting
`(pref, J, U, V)` consistent with the first `r` bits of `P`, dense on `(J, z_{\bar J})`, with
`Δ(U, V, J) ≤ r · (1 + 2/n) - 0.005 (1 + 2/n) b |Jᶜ|`. -/
private theorem construct_rectangle_prefix {n b c : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (P : DetProtocol (Fin n → BitString b) (Fin n → BitString b) c) :
    ∀ (r : ℕ) (hr : r ≤ c),
      ∃ T : DecisionTree (Fin n) (PrefixState n b r),
        ∀ z : BitString n,
          let st := T.eval z
          T.queries z = st.rect.Jᶜ ∧
          (∀ x ∈ st.rect.U, ∀ y ∈ st.rect.V,
            P.transcriptPrefix x y r hr = st.pref) ∧
          (∀ x ∈ st.rect.U, ∀ y ∈ st.rect.V,
            ∀ i ∈ st.rect.Jᶜ, ipGadget (x i) (y i) = z i) ∧
          (unifOnCoord st.rect.J st.rect.U st.rect.hU).IsDense (99 / 100 : ℝ) ∧
          (unifOnCoord st.rect.J st.rect.V st.rect.hV).IsDense (99 / 100 : ℝ) ∧
          potential st.rect.J st.rect.U st.rect.V st.rect.hU st.rect.hV ≤
            (r : ℝ) * (1 + 2 / (n : ℝ)) -
              (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * (st.rect.Jᶜ.card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : ((2 ^ 21 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb100 : (100 : ℝ) ≤ (b : ℝ) := by
    have hlog21 : (21 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (21 : ℝ) = ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      linarith
    linarith
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨DecisionTree.leaf ⟨Fin.elim0, ⟨Finset.univ, Finset.univ, Finset.univ,
      Finset.univ_nonempty, Finset.univ_nonempty⟩⟩, fun z => ?_⟩
    have hunif_dense :
        (unifOnCoord (Finset.univ : Finset (Fin n))
          (Finset.univ : Finset (Fin n → BitString b)) Finset.univ_nonempty).IsDense
          (99 / 100 : ℝ) := by
      have heq :
          unifOnCoord (Finset.univ : Finset (Fin n))
            (Finset.univ : Finset (Fin n → BitString b)) Finset.univ_nonempty =
          FinDist.uniformOfFinset
            (Finset.univ : Finset (↥(Finset.univ : Finset (Fin n)) → BitString b))
            Finset.univ_nonempty := by
        ext a
        rw [unifOnCoord_prob, FinDist.uniformOfFinset_prob]
        simp only [Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
        have h1 : ((Finset.univ : Finset (Fin n → BitString b)).filter
            fun x => (fun i : ↥(Finset.univ : Finset (Fin n)) => x i.1) = a).card = 1 := by
          have hs : ((Finset.univ : Finset (Fin n → BitString b)).filter
              fun x => (fun i : ↥(Finset.univ : Finset (Fin n)) => x i.1) = a) =
              {fun i => a ⟨i, Finset.mem_univ i⟩} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩,
              fun h => h ▸ funext fun _ => rfl⟩
          rw [hs, Finset.card_singleton]
        have h2 : (Finset.univ : Finset (Fin n → BitString b)).card =
            (Finset.univ : Finset (↥(Finset.univ : Finset (Fin n)) → BitString b)).card := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [h1, h2]; simp
      rw [heq]
      exact (FinDist.uniformOfFinset_univ_isDense Finset.univ).mono_delta (by norm_num)
    simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.compl_univ,
      Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
      DetProtocol.transcriptPrefix_zero]
    refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim,
      hunif_dense, hunif_dense, ?_⟩
    rw [potential_univ_eq_zero]
  | succ r ih =>
    intro hr
    obtain ⟨Tprev, hTprev⟩ := ih (Nat.le_of_succ_le hr)
    -- For each leaf `ps : PrefixState n b r` (assuming valid density), perform one communication
    -- halving step followed by `restore_both_dense_tree`.
    have hstep (ps : PrefixState n b r) :
        ∃ Tstep : DecisionTree (Fin n) (PrefixState n b (r + 1)),
          ((unifOnCoord ps.rect.J ps.rect.U ps.rect.hU).IsDense (99 / 100 : ℝ) ∧
           (unifOnCoord ps.rect.J ps.rect.V ps.rect.hV).IsDense (99 / 100 : ℝ)) →
          ∀ z : BitString n,
            let st := Tstep.eval z
            st.rect.J ⊆ ps.rect.J ∧
            Tstep.queries z = ps.rect.J \ st.rect.J ∧
            st.rect.U ⊆ ps.rect.U ∧
            st.rect.V ⊆ ps.rect.V ∧
            (∀ x ∈ st.rect.U, ∀ y ∈ st.rect.V,
              st.pref = Fin.snoc ps.pref
                (if r % 2 = 0 then P.aliceMsg ⟨r, hr⟩ ps.pref x
                  else P.bobMsg ⟨r, hr⟩ ps.pref y)) ∧
            (∀ x ∈ st.rect.U, ∀ y ∈ st.rect.V,
              ∀ i ∈ ps.rect.J \ st.rect.J, ipGadget (x i) (y i) = z i) ∧
            (unifOnCoord st.rect.J st.rect.U st.rect.hU).IsDense (99 / 100 : ℝ) ∧
            (unifOnCoord st.rect.J st.rect.V st.rect.hV).IsDense (99 / 100 : ℝ) ∧
            potential st.rect.J st.rect.U st.rect.V st.rect.hU st.rect.hV ≤
              potential ps.rect.J ps.rect.U ps.rect.V ps.rect.hU ps.rect.hV +
                (1 + 2 / (n : ℝ)) -
                (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) *
                  ((ps.rect.J \ st.rect.J).card : ℝ) := by
      by_cases hvalid :
          (unifOnCoord ps.rect.J ps.rect.U ps.rect.hU).IsDense (99 / 100 : ℝ) ∧
          (unifOnCoord ps.rect.J ps.rect.V ps.rect.hV).IsDense (99 / 100 : ℝ)
      · by_cases hpar : r % 2 = 0
        · -- Alice speaks: split `ps.rect.U` by `P.aliceMsg ⟨r, hr⟩ ps.pref x`.
          let U0 := ps.rect.U.filter fun x => P.aliceMsg ⟨r, hr⟩ ps.pref x = false
          let U1 := ps.rect.U.filter fun x => P.aliceMsg ⟨r, hr⟩ ps.pref x = true
          have hsum_card : U0.card + U1.card = ps.rect.U.card := by
            have h := Finset.card_filter_add_card_filter_not
              (s := ps.rect.U) (p := fun x => P.aliceMsg ⟨r, hr⟩ ps.pref x = false)
            have h1 : (ps.rect.U.filter fun x => ¬P.aliceMsg ⟨r, hr⟩ ps.pref x = false) = U1 := by
              ext x; simp [U1]
            rwa [h1] at h
          let bit : Bool := decide (U0.card < U1.card)
          let U' : Finset (Fin n → BitString b) := if bit then U1 else U0
          have hU'sub : U' ⊆ ps.rect.U := by
            dsimp only [U']; split_ifs <;> exact Finset.filter_subset _ _
          have hU'msg : ∀ x ∈ U', P.aliceMsg ⟨r, hr⟩ ps.pref x = bit := by
            intro x hx
            dsimp only [U'] at hx
            cases hbit : bit <;>
              simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hx <;>
              exact (Finset.mem_filter.mp hx).2
          have hU'half : (ps.rect.U.card : ℝ) / 2 ≤ (U'.card : ℝ) := by
            have hnat : ps.rect.U.card ≤ 2 * U'.card := by
              dsimp only [U', bit]
              by_cases hlt : U0.card < U1.card <;>
                simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
            have hreal : (ps.rect.U.card : ℝ) ≤ 2 * (U'.card : ℝ) := by exact_mod_cast hnat
            linarith
          have hU'ne : U'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            rw [hemp, Finset.card_empty, Nat.cast_zero] at hU'half
            linarith [(Nat.cast_pos.mpr ps.rect.hU.card_pos : (0 : ℝ) < (ps.rect.U.card : ℝ))]
          have hU'98 : (unifOnCoord ps.rect.J U' hU'ne).IsDense (98 / 100 : ℝ) :=
            isDense_of_half_subset hb100 ps.rect.J hU'sub ps.rect.hU hU'ne hU'half hvalid.1
          have hpot_half :
              potential ps.rect.J U' ps.rect.V hU'ne ps.rect.hV ≤
                potential ps.rect.J ps.rect.U ps.rect.V ps.rect.hU ps.rect.hV + 1 := by
            have hmin := minEntropy_subset_ge ps.rect.J hU'sub ps.rect.hU hU'ne
            have hUpos : (0 : ℝ) < (ps.rect.U.card : ℝ) := Nat.cast_pos.mpr ps.rect.hU.card_pos
            have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'ne.card_pos
            have hlog : Real.logb 2 ((ps.rect.U.card : ℝ) / (U'.card : ℝ)) ≤ 1 := by
              calc Real.logb 2 ((ps.rect.U.card : ℝ) / (U'.card : ℝ))
                  ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (div_pos hUpos hU'pos)
                      (by rw [div_le_iff₀ hU'pos]; linarith)
                _ = 1 := Real.logb_self_eq_one (by norm_num)
            unfold potential; linarith
          obtain ⟨Trest, hTrest⟩ := restore_both_dense_tree hn hb ps.rect.J.card ps.rect.J le_rfl
            U' ps.rect.V hU'ne ps.rect.hV (Or.inl ⟨hU'98.mono_delta (by norm_num), hvalid.2⟩)
          refine ⟨Trest.map fun rs => ⟨Fin.snoc ps.pref bit, rs⟩, fun _ z => ?_⟩
          obtain ⟨hJsub, hq, hUsub, hVsub, hgad, hdU, hdV, hpot_rest⟩ := hTrest z
          rw [DecisionTree.eval_map, queries_map]
          refine ⟨hJsub, hq, hUsub.trans hU'sub, hVsub, ?_, hgad, hdU, hdV, by linarith⟩
          intro x hx _ _
          simp only [hpar, ↓reduceIte, hU'msg x (hUsub hx)]
        · -- Bob speaks: symmetric split on `ps.rect.V`.
          let V0 := ps.rect.V.filter fun y => P.bobMsg ⟨r, hr⟩ ps.pref y = false
          let V1 := ps.rect.V.filter fun y => P.bobMsg ⟨r, hr⟩ ps.pref y = true
          have hsum_card : V0.card + V1.card = ps.rect.V.card := by
            have h := Finset.card_filter_add_card_filter_not
              (s := ps.rect.V) (p := fun y => P.bobMsg ⟨r, hr⟩ ps.pref y = false)
            have h1 : (ps.rect.V.filter fun y => ¬P.bobMsg ⟨r, hr⟩ ps.pref y = false) = V1 := by
              ext y; simp [V1]
            rwa [h1] at h
          let bit : Bool := decide (V0.card < V1.card)
          let V' : Finset (Fin n → BitString b) := if bit then V1 else V0
          have hV'sub : V' ⊆ ps.rect.V := by
            dsimp only [V']; split_ifs <;> exact Finset.filter_subset _ _
          have hV'msg : ∀ y ∈ V', P.bobMsg ⟨r, hr⟩ ps.pref y = bit := by
            intro y hy
            dsimp only [V'] at hy
            cases hbit : bit <;>
              simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hy <;>
              exact (Finset.mem_filter.mp hy).2
          have hV'half : (ps.rect.V.card : ℝ) / 2 ≤ (V'.card : ℝ) := by
            have hnat : ps.rect.V.card ≤ 2 * V'.card := by
              dsimp only [V', bit]
              by_cases hlt : V0.card < V1.card <;>
                simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
            have hreal : (ps.rect.V.card : ℝ) ≤ 2 * (V'.card : ℝ) := by exact_mod_cast hnat
            linarith
          have hV'ne : V'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            rw [hemp, Finset.card_empty, Nat.cast_zero] at hV'half
            linarith [(Nat.cast_pos.mpr ps.rect.hV.card_pos : (0 : ℝ) < (ps.rect.V.card : ℝ))]
          have hV'98 : (unifOnCoord ps.rect.J V' hV'ne).IsDense (98 / 100 : ℝ) :=
            isDense_of_half_subset hb100 ps.rect.J hV'sub ps.rect.hV hV'ne hV'half hvalid.2
          have hpot_half :
              potential ps.rect.J ps.rect.U V' ps.rect.hU hV'ne ≤
                potential ps.rect.J ps.rect.U ps.rect.V ps.rect.hU ps.rect.hV + 1 := by
            have hmin := minEntropy_subset_ge ps.rect.J hV'sub ps.rect.hV hV'ne
            have hVpos : (0 : ℝ) < (ps.rect.V.card : ℝ) := Nat.cast_pos.mpr ps.rect.hV.card_pos
            have hV'pos : (0 : ℝ) < (V'.card : ℝ) := Nat.cast_pos.mpr hV'ne.card_pos
            have hlog : Real.logb 2 ((ps.rect.V.card : ℝ) / (V'.card : ℝ)) ≤ 1 := by
              calc Real.logb 2 ((ps.rect.V.card : ℝ) / (V'.card : ℝ))
                  ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (div_pos hVpos hV'pos)
                      (by rw [div_le_iff₀ hV'pos]; linarith)
                _ = 1 := Real.logb_self_eq_one (by norm_num)
            unfold potential; linarith
          obtain ⟨Trest, hTrest⟩ := restore_both_dense_tree hn hb ps.rect.J.card ps.rect.J le_rfl
            ps.rect.U V' ps.rect.hU hV'ne (Or.inr ⟨hvalid.1, hV'98.mono_delta (by norm_num)⟩)
          refine ⟨Trest.map fun rs => ⟨Fin.snoc ps.pref bit, rs⟩, fun _ z => ?_⟩
          obtain ⟨hJsub, hq, hUsub, hVsub, hgad, hdU, hdV, hpot_rest⟩ := hTrest z
          rw [DecisionTree.eval_map, queries_map]
          refine ⟨hJsub, hq, hUsub, hVsub.trans hV'sub, ?_, hgad, hdU, hdV, by linarith⟩
          intro _ _ y hy
          simp only [hpar, ↓reduceIte, hV'msg y (hVsub hy)]
      · exact ⟨DecisionTree.leaf ⟨Fin.snoc ps.pref false, ps.rect⟩, fun h => absurd h hvalid⟩
    choose stepTree hstepTree using hstep
    refine ⟨treeBind Tprev stepTree, fun z => ?_⟩
    obtain ⟨hq1, htr1, hgad1, hdU1, hdV1, hpot1⟩ := hTprev z
    obtain ⟨hJsub, hq2, hUsub, hVsub, hmsg, hgad2, hdU2, hdV2, hpot2⟩ :=
      hstepTree (Tprev.eval z) ⟨hdU1, hdV1⟩ z
    rw [eval_treeBind, queries_treeBind, hq1, hq2]
    set st := (stepTree (Tprev.eval z)).eval z
    have hunion_compl :
        (Tprev.eval z).rect.Jᶜ ∪ ((Tprev.eval z).rect.J \ st.rect.J) = st.rect.Jᶜ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
      constructor
      · rintro (hi | ⟨_, hi⟩)
        · exact fun h => hi (hJsub h)
        · exact hi
      · intro hi
        by_cases hJ : i ∈ (Tprev.eval z).rect.J
        · exact Or.inr ⟨hJ, hi⟩
        · exact Or.inl hJ
    have hdisj_compl : Disjoint (Tprev.eval z).rect.Jᶜ ((Tprev.eval z).rect.J \ st.rect.J) :=
      Finset.disjoint_left.mpr fun i hi h2 => (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp h2).1
    refine ⟨hunion_compl, ?_, ?_, hdU2, hdV2, ?_⟩
    · intro x hx y hy
      rw [DetProtocol.transcriptPrefix_succ, htr1 x (hUsub hx) y (hVsub hy)]
      exact (hmsg x hx y hy).symm
    · intro x hx y hy i hi
      rw [← hunion_compl] at hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact hgad1 x (hUsub hx) y (hVsub hy) i hi1
      · exact hgad2 x hx y hy i hi2
    · have hcard_add : (st.rect.Jᶜ.card : ℝ) =
          ((Tprev.eval z).rect.Jᶜ.card : ℝ) + (((Tprev.eval z).rect.J \ st.rect.J).card : ℝ) := by
        rw [← hunion_compl, Finset.card_union_of_disjoint hdisj_compl, Nat.cast_add]
      rw [hcard_add, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Pruning a decision tree by removing redundant repeated queries along every path guarantees that
`T'.depth ≤ max_z |(T'.queries z)|`, preserving both `eval` and `queries`. -/
private def dedupTree {ι β : Type*} [DecidableEq ι] (seen : Finset ι) (assign : ι → Bool) :
    DecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if i ∈ seen then
      if assign i then dedupTree seen assign t₁ else dedupTree seen assign t₀
    else
      .node i
        (dedupTree (insert i seen) (Function.update assign i false) t₀)
        (dedupTree (insert i seen) (Function.update assign i true) t₁)

private theorem eval_dedupTree {ι β : Type*} [DecidableEq ι] (seen : Finset ι) (assign x : ι → Bool)
    (t : DecisionTree ι β) (hagree : ∀ i ∈ seen, assign i = x i) :
    (dedupTree seen assign t).eval x = t.eval x := by
  induction t generalizing seen assign with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [dedupTree]
    by_cases hi : i ∈ seen
    · simp only [hi, ↓reduceIte, DecisionTree.eval_node]
      rw [hagree i hi]
      cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        exact ih₀ seen assign hagree
      · simp only [↓reduceIte, Bool.cond_true]
        exact ih₁ seen assign hagree
    · simp only [hi, ↓reduceIte, DecisionTree.eval_node]
      cases hx : x i
      · simp only [Bool.cond_false]
        refine ih₀ (insert i seen) (Function.update assign i false) fun j hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [hx]
        · have hji : j ≠ i := fun h => hi (h ▸ hj')
          simp [hji, hagree j hj']
      · simp only [Bool.cond_true]
        refine ih₁ (insert i seen) (Function.update assign i true) fun j hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [hx]
        · have hji : j ≠ i := fun h => hi (h ▸ hj')
          simp [hji, hagree j hj']

private theorem queries_dedupTree_subset {ι β : Type*} [DecidableEq ι] (seen : Finset ι)
    (assign x : ι → Bool) (t : DecisionTree ι β) (hagree : ∀ i ∈ seen, assign i = x i) :
    (dedupTree seen assign t).queries x ∪ seen = t.queries x ∪ seen := by
  induction t generalizing seen assign with
  | leaf b => simp [dedupTree, DecisionTree.queries_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [dedupTree]
    by_cases hi : i ∈ seen
    · simp only [hi, ↓reduceIte, DecisionTree.queries_node]
      rw [hagree i hi]
      cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, ih₀ seen assign hagree,
          Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hi)]
      · simp only [↓reduceIte, Bool.cond_true, ih₁ seen assign hagree, Finset.insert_union,
          Finset.insert_eq_of_mem (Finset.mem_union_right _ hi)]
    · simp only [hi, ↓reduceIte, DecisionTree.queries_node]
      cases hx : x i
      · simp only [Bool.cond_false]
        have hrec := ih₀ (insert i seen) (Function.update assign i false) fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [hx]
          · have hji : j ≠ i := fun h => hi (h ▸ hj')
            simp [hji, hagree j hj']
        ext j
        have hj := congrArg (fun s => j ∈ s) hrec
        simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
        tauto
      · simp only [Bool.cond_true]
        have hrec := ih₁ (insert i seen) (Function.update assign i true) fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [hx]
          · have hji : j ≠ i := fun h => hi (h ▸ hj')
            simp [hji, hagree j hj']
        ext j
        have hj := congrArg (fun s => j ∈ s) hrec
        simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
        tauto

private theorem depth_dedupTree_le {ι β : Type*} [DecidableEq ι] (seen : Finset ι)
    (assign : ι → Bool) (t : DecisionTree ι β) (D : ℕ)
    (hD : ∀ x : ι → Bool, (∀ i ∈ seen, assign i = x i) → (t.queries x ∪ seen).card ≤ D) :
    (dedupTree seen assign t).depth + seen.card ≤ D := by
  induction t generalizing seen assign with
  | leaf b =>
    simp only [dedupTree, DecisionTree.depth_leaf, zero_add]
    have h := hD assign (fun _ _ => rfl)
    simp only [DecisionTree.queries_leaf, Finset.empty_union] at h
    exact h
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [dedupTree]
    by_cases hi : i ∈ seen
    · simp only [hi, ↓reduceIte]
      cases ha : assign i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ih₀ seen assign fun x hagree => ?_
        have h := hD x hagree
        have hxi : x i = false := (hagree i hi).symm.trans ha
        simp only [DecisionTree.queries_node, hxi, Bool.cond_false, Finset.insert_union,
          Finset.insert_eq_of_mem (Finset.mem_union_right _ hi)] at h
        exact h
      · simp only [↓reduceIte]
        refine ih₁ seen assign fun x hagree => ?_
        have h := hD x hagree
        have hxi : x i = true := (hagree i hi).symm.trans ha
        simp only [DecisionTree.queries_node, hxi, Bool.cond_true, Finset.insert_union,
          Finset.insert_eq_of_mem (Finset.mem_union_right _ hi)] at h
        exact h
    · simp only [hi, ↓reduceIte, DecisionTree.depth_node]
      have h0 : (dedupTree (insert i seen) (Function.update assign i false) t₀).depth +
          (insert i seen).card ≤ D := by
        refine ih₀ (insert i seen) (Function.update assign i false) fun x hagree => ?_
        have hagree' : ∀ j ∈ seen, assign j = x j := fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa [hji] using hagree j (Finset.mem_insert_of_mem hj)
        have hxi : x i = false := by
          simpa using (hagree i (Finset.mem_insert_self i seen)).symm
        have h := hD x hagree'
        simp only [DecisionTree.queries_node, hxi, Bool.cond_false] at h
        have hset : t₀.queries x ∪ insert i seen = insert i (t₀.queries x) ∪ seen := by
          ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rwa [hset]
      have h1 : (dedupTree (insert i seen) (Function.update assign i true) t₁).depth +
          (insert i seen).card ≤ D := by
        refine ih₁ (insert i seen) (Function.update assign i true) fun x hagree => ?_
        have hagree' : ∀ j ∈ seen, assign j = x j := fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa [hji] using hagree j (Finset.mem_insert_of_mem hj)
        have hxi : x i = true := by
          simpa using (hagree i (Finset.mem_insert_self i seen)).symm
        have h := hD x hagree'
        simp only [DecisionTree.queries_node, hxi, Bool.cond_true] at h
        have hset : t₁.queries x ∪ insert i seen = insert i (t₁.queries x) ∪ seen := by
          ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rwa [hset]
      rw [Finset.card_insert_of_notMem hi] at h0 h1
      omega

/-- **Lemma 4.2 (`lem:construct_rectangle`)**: Let `n ≥ 2^21`, `b ≥ 20 log₂ n`, and let `P` be a
`c`-bit alternating deterministic classical communication protocol on `Λ^n × Λ^n`. There exists a
deterministic decision tree `T` on `{0, 1}^n` of depth `T.depth ≤ ⌊200 c / b⌋` (i.e.
`(T.depth : ℝ) ≤ 200 c / b`) such that for every input `z : BitString n`, letting
`(m, U, V) := T.eval z` and `J := (T.queries z)ᶜ`:
1. `U ⊆ P.rectAliceFinset m` and `V ⊆ P.rectBobFinset m` (so `U × V ⊆ R_m`);
2. `IsDenseRectangle J (fun i => z i.1) U V`. -/
theorem construct_rectangle {n b c : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (P : DetProtocol (Fin n → BitString b) (Fin n → BitString b) c) :
    ∃ T : DecisionTree (Fin n)
        (BitString c × Finset (Fin n → BitString b) × Finset (Fin n → BitString b)),
      (T.depth : ℝ) ≤ 200 * (c : ℝ) / (b : ℝ) ∧
      ∀ z : BitString n,
        let (m, U, V) := T.eval z
        U ⊆ P.rectAliceFinset m ∧
        V ⊆ P.rectBobFinset m ∧
        IsDenseRectangle (T.queries z)ᶜ (fun i => z i.1) U V := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : ((2 ^ 21 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hlog21 : (21 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (21 : ℝ) = ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      linarith
    linarith
  obtain ⟨Traw, hTraw⟩ := construct_rectangle_prefix hn hb P c le_rfl
  let Tpruned : DecisionTree (Fin n) (PrefixState n b c) :=
    dedupTree ∅ (fun _ => false) Traw
  let T := Tpruned.map fun ps => (ps.pref, ps.rect.U, ps.rect.V)
  have hq_bound (z : BitString n) : ((Traw.queries z).card : ℝ) ≤ 200 * (c : ℝ) / (b : ℝ) := by
    obtain ⟨hq, -, -, -, -, hpot⟩ := hTraw z
    have h0 := potential_nonneg (Traw.eval z).rect.J (Traw.eval z).rect.U (Traw.eval z).rect.V
      (Traw.eval z).rect.hU (Traw.eval z).rect.hV
    have hfac : (0 : ℝ) < 1 + 2 / (n : ℝ) := by positivity
    have hle : (5 / 1000 : ℝ) * (1 + 2 / (n : ℝ)) * (b : ℝ) * ((Traw.eval z).rect.Jᶜ.card : ℝ) ≤
        (c : ℝ) * (1 + 2 / (n : ℝ)) := by linarith
    have hcancel : (5 / 1000 : ℝ) * (b : ℝ) * ((Traw.eval z).rect.Jᶜ.card : ℝ) ≤ (c : ℝ) := by
      have : (1 + 2 / (n : ℝ)) * ((5 / 1000 : ℝ) * (b : ℝ) * ((Traw.eval z).rect.Jᶜ.card : ℝ)) ≤
          (1 + 2 / (n : ℝ)) * (c : ℝ) := by linarith
      exact le_of_mul_le_mul_left this hfac
    rw [hq, le_div_iff₀ hb_pos]
    linarith
  have hdepth_le : (T.depth : ℝ) ≤ 200 * (c : ℝ) / (b : ℝ) := by
    have hnat_bound : ∀ z : BitString n,
        (Traw.queries z ∪ ∅).card ≤ Nat.floor (200 * (c : ℝ) / (b : ℝ)) := by
      intro z
      rw [Finset.union_empty]
      exact Nat.le_floor (hq_bound z)
    have hd := depth_dedupTree_le ∅ (fun _ => false) Traw (Nat.floor (200 * (c : ℝ) / (b : ℝ)))
      (fun z _ => hnat_bound z)
    simp only [Finset.card_empty, add_zero] at hd
    rw [DecisionTree.depth_map]
    exact (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  refine ⟨T, hdepth_le, fun z => ?_⟩
  have heval_T : T.eval z =
      ((Traw.eval z).pref, (Traw.eval z).rect.U, (Traw.eval z).rect.V) := by
    rw [DecisionTree.eval_map, eval_dedupTree ∅ (fun _ => false) z Traw
      (fun _ h => (Finset.notMem_empty _ h).elim)]
  have hqueries_T : T.queries z = Traw.queries z := by
    rw [queries_map]
    have h := queries_dedupTree_subset ∅ (fun _ => false) z Traw
      (fun _ h => (Finset.notMem_empty _ h).elim)
    simpa only [Finset.union_empty] using h
  obtain ⟨hq, htr, hgad, hdU, hdV, -⟩ := hTraw z
  rw [heval_T, hqueries_T, hq, compl_compl]
  have hsubA : (Traw.eval z).rect.U ⊆ P.rectAliceFinset (Traw.eval z).pref := fun x hx => by
    obtain ⟨y₀, hy₀⟩ := (Traw.eval z).rect.hV
    exact (P.mem_rectAliceFinset _ x).mpr ((P.transcript_eq_iff x y₀ _).mp (htr x hx y₀ hy₀)).1
  have hsubB : (Traw.eval z).rect.V ⊆ P.rectBobFinset (Traw.eval z).pref := fun y hy => by
    obtain ⟨x₀, hx₀⟩ := (Traw.eval z).rect.hU
    exact (P.mem_rectBobFinset _ y).mpr ((P.transcript_eq_iff x₀ y _).mp (htr x₀ hx₀ y hy)).2
  exact ⟨hsubA, hsubB, (Traw.eval z).rect.hU, (Traw.eval z).rect.hV,
    fun x hx y hy i => hgad x hx y hy i.1 i.2, hdU, hdV⟩

end Papers.arxiv_2511_17227
