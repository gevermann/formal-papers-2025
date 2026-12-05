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

public import Papers.arxiv_2511_17227.DiscrepancyBound
public import Papers.arxiv_2511_17227.DualPolynomial
public import Papers.arxiv_2511_17227.PointwiseUniform
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.TracePower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Communication Lower Bounds on Dense Rectangles

Formalization of Section 3 (`contents/lower.tex`) of arXiv:2511.17227:
- **Lemma 3.2 (`lem:bound_one_norm_and_ip`)**: `‖Ψ‖₁ ≤ 1.01` and `⟨F, Ψ⟩ ≥ 0.33` for the
  lifted dual matrix `Ψ(u, v) = (2^|J| / |R|) · ψ(G^J(x, y))` on a `0.99`-dense rectangle
  (`n ≥ 18`, `b ≥ 20 log₂ n`);
- **Proposition 3.4 (`prop:count_valid`)**: counting valid difference pairs `(w₁, w₂)` in the
  fourth-moment trace expansion;
- **Proposition 3.3 (`prop:bound_each_trace`)**:
  `|tr(M_{S₁} M_{T₁}ᵀ M_{S₂} M_{T₂}ᵀ)| / |R|² ≤ 2^(-0.11 b (|S₁| + |T₁| + |S₂| + |T₂|))`;
- **Lemma 3.3 (`lem:bound_spectral_norm`)**: for `d ≥ 1`, `n ≥ 16`, `b ≥ 20 log₂ n`,
  `‖Ψ‖ √|R| ≤ 2^(-0.055 b d) ≤ n^(-1.1 d)`, together with a boundary counterexample at `d = 0`;
- **Theorem 3.1 (`thm:lifting_on_rectangle`)**: on any `0.99`-dense rectangle (`n ≥ 32`,
  `b ≥ 20 log₂ n`), `(1 / 200) · deg_{1/3}(f) · b ≤ Q^*_{0.1}(F)`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Core definitions for the lifted witness matrix and character matrices -/

/-- Lifted dual witness matrix `Ψ(u, v) = (2^|J| / (|U| · |V|)) · ψ(G^J(u.1, v.1))` on a
rectangle `U × V ⊆ (Λ^J × α) × (Λ^J × β)` (`contents/lower.tex:35`). -/
@[expose] noncomputable def liftedWitnessMatrix {ι α β : Type*}
    {b : ℕ} {J : Finset ι} (U : Finset ((J → BitString b) × α))
    (V : Finset ((J → BitString b) × β)) (ψ : (J → Bool) → ℝ) :
    Matrix ↥U ↥V ℝ :=
  Matrix.of fun u v =>
    (2 : ℝ) ^ J.card / ((U.card : ℝ) * (V.card : ℝ)) * ψ (ipGadgetOn J u.1.1 v.1.1)

/-- Character evaluation `χ_S(x, y) = ∏_{i ∈ S} (-1)^{G(x_i, y_i)}` on coordinate subset `S ⊆ J`. -/
@[expose] def gadgetChi {ι : Type*} {b : ℕ} {J S : Finset ι} (hS : S ⊆ J)
    (x y : J → BitString b) : ℝ :=
  ∏ i : S, signVal (ipGadget (x ⟨i.1, hS i.2⟩) (y ⟨i.1, hS i.2⟩))

/-- Character matrix `M_S(u, v) = χ_S(G^J(u.1, v.1))` restricted to rectangle `U × V`
(`contents/lower.tex:89`). -/
@[expose] def gadgetCharMatrix {ι α β : Type*} {b : ℕ} {J S : Finset ι}
    (hS : S ⊆ J) (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β)) :
    Matrix ↥U ↥V ℝ :=
  Matrix.of fun u v => gadgetChi hS u.1.1 v.1.1

/-- Valid difference pairs `(w₁, w₂) ∈ Λ^{S₁ ∪ T₂} × Λ^{S₂ ∪ T₁}` (`contents/lower.tex:150-151`):
`(w₁)_{A₁ ∪ A₂} = (w₂)_{A₁ ∪ A₂}`, `(w₁)_{B₁ ∪ C₂} = 0`, and `(w₂)_{C₁ ∪ B₂} = 0`, where
`A₁ = S₁ ∩ T₁`, `B₁ = S₁ \ T₁`, `C₁ = T₁ \ S₁`, `A₂ = S₂ ∩ T₂`, `B₂ = S₂ \ T₂`, `C₂ = T₂ \ S₂`. -/
@[expose] def IsValidPair {ι : Type*} [DecidableEq ι] {b : ℕ} (S₁ T₁ S₂ T₂ : Finset ι)
    (w₁ : ↥(S₁ ∪ T₂) → BitString b) (w₂ : ↥(S₂ ∪ T₁) → BitString b) : Prop :=
  (∀ i : ↥((S₁ ∩ T₁) ∪ (S₂ ∩ T₂)),
      w₁ ⟨i.1, by have h := i.2; simp only [Finset.mem_union, Finset.mem_inter] at h ⊢; tauto⟩ =
      w₂ ⟨i.1, by have h := i.2; simp only [Finset.mem_union, Finset.mem_inter] at h ⊢; tauto⟩) ∧
  (∀ i : ↥((S₁ \ T₁) ∪ (T₂ \ S₂)),
      w₁ ⟨i.1, by have h := i.2; simp only [Finset.mem_union, Finset.mem_sdiff] at h ⊢; tauto⟩ =
      fun _ => false) ∧
  (∀ i : ↥((T₁ \ S₁) ∪ (S₂ \ T₂)),
      w₂ ⟨i.1, by have h := i.2; simp only [Finset.mem_union, Finset.mem_sdiff] at h ⊢; tauto⟩ =
      fun _ => false)

instance instDecidableIsValidPair {ι : Type*} [DecidableEq ι] {b : ℕ}
    (S₁ T₁ S₂ T₂ : Finset ι)
    (w₁ : ↥(S₁ ∪ T₂) → BitString b) (w₂ : ↥(S₂ ∪ T₁) → BitString b) :
    Decidable (IsValidPair S₁ T₁ S₂ T₂ w₁ w₂) := by
  unfold IsValidPair
  infer_instance

/-! ### Lemma 3.2: ℓ₁-norm and inner product of the lifted witness (`lem:bound_one_norm_and_ip`) -/

/-- Pushing a function of `G^J(u.1, v.1)` summed over `U × V` down to `𝒟_{G^J(X, Y)}`. -/
private theorem sum_rectangle_eq_sum_gadgetDist {ι α β : Type*} [DecidableEq ι]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {b : ℕ} {J : Finset ι}
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty) (g : (J → Bool) → ℝ) :
    let μX : FinDist (J → BitString b) := (FinDist.uniformOfFinset U hU).map Prod.fst
    let μY : FinDist (J → BitString b) := (FinDist.uniformOfFinset V hV).map Prod.fst
    (∑ u : U, ∑ v : V,
        (2 : ℝ) ^ J.card / ((U.card : ℝ) * (V.card : ℝ)) * g (ipGadgetOn J u.1.1 v.1.1)) =
      ∑ z : J → Bool, (2 : ℝ) ^ J.card * g z *
        ((μX.prod μY).map fun p => ipGadgetOn J p.1 p.2).prob z := by
  intro μX μY
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  -- First rewrite RHS via `FinDist.sum_map_mul` to a sum over `x, y : J → BitString b`.
  have hrhs :
      (∑ z : J → Bool, (2 : ℝ) ^ J.card * g z *
        ((μX.prod μY).map fun p => ipGadgetOn J p.1 p.2).prob z) =
      ∑ x : J → BitString b, ∑ y : J → BitString b,
        μX.prob x * μY.prob y * ((2 : ℝ) ^ J.card * g (ipGadgetOn J x y)) := by
    have h1 := FinDist.sum_map_mul (μX.prod μY) (fun p => ipGadgetOn J p.1 p.2)
      (fun z => (2 : ℝ) ^ J.card * g z)
    rw [Fintype.sum_prod_type] at h1
    calc ∑ z : J → Bool, (2 : ℝ) ^ J.card * g z *
            ((μX.prod μY).map fun p => ipGadgetOn J p.1 p.2).prob z
        = ∑ z : J → Bool, ((μX.prod μY).map fun p => ipGadgetOn J p.1 p.2).prob z *
            ((2 : ℝ) ^ J.card * g z) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ x : J → BitString b, ∑ y : J → BitString b,
            (μX.prod μY).prob (x, y) * ((2 : ℝ) ^ J.card * g (ipGadgetOn J x y)) := h1
      _ = _ :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [FinDist.prod_prob]
  rw [hrhs]
  -- Now expand `μX.prob x` and `μY.prob y` back to sums over `U` and `V`.
  have hμX_sum (h : (J → BitString b) → ℝ) :
      ∑ x : J → BitString b, μX.prob x * h x =
        ∑ u : U, (U.card : ℝ)⁻¹ * h u.1.1 := by
    dsimp only [μX]
    rw [FinDist.sum_map_mul, Finset.sum_coe_sort U (fun p => (U.card : ℝ)⁻¹ * h p.1)]
    simp only [FinDist.uniformOfFinset_prob, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hμY_sum (h : (J → BitString b) → ℝ) :
      ∑ y : J → BitString b, μY.prob y * h y =
        ∑ v : V, (V.card : ℝ)⁻¹ * h v.1.1 := by
    dsimp only [μY]
    rw [FinDist.sum_map_mul, Finset.sum_coe_sort V (fun p => (V.card : ℝ)⁻¹ * h p.1)]
    simp only [FinDist.uniformOfFinset_prob, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hstep1 :
      (∑ x : J → BitString b, ∑ y : J → BitString b,
        μX.prob x * μY.prob y * ((2 : ℝ) ^ J.card * g (ipGadgetOn J x y))) =
      ∑ x : J → BitString b, μX.prob x *
        ∑ y : J → BitString b, μY.prob y * ((2 : ℝ) ^ J.card * g (ipGadgetOn J x y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hstep1, hμX_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hμY_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp [hUpos.ne', hVpos.ne']

/-- **Lemma 3.2 (`lem:bound_one_norm_and_ip`)**: Let `n ≥ 18`, `b ≥ 20 log₂ n`, `J ⊆ [n]`,
`U ⊆ Λ^J × α`, `V ⊆ Λ^J × β` nonempty such that the `Λ^J`-marginals `X, Y` of the uniform
distributions on `U, V` are `0.99`-dense. For any `{±1}`-valued `f : {0, 1}^J → {±1}` and dual
polynomial `ψ` with `‖ψ‖₁ = 1` and `⟨f, ψ⟩ ≥ 1 / 3`, the lifted matrix `Ψ` satisfies
`‖Ψ‖₁ ≤ 1.01` and `⟨F, Ψ⟩ ≥ 0.33`. -/
theorem bound_one_norm_and_ip {n b : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hn : 18 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (J : Finset (Fin n))
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hμX : ((FinDist.uniformOfFinset U hU).map Prod.fst).IsDense (99 / 100 : ℝ))
    (hμY : ((FinDist.uniformOfFinset V hV).map Prod.fst).IsDense (99 / 100 : ℝ))
    {f ψ : (J → Bool) → ℝ} (hf : IsSignValued f)
    (hψ1 : l1Norm ψ = 1) (hψip : (1 / 3 : ℝ) ≤ innerProd f ψ) :
    l1Norm (Function.uncurry (liftedWitnessMatrix U V ψ)) ≤ 101 / 100 ∧
    (33 / 100 : ℝ) ≤
      innerProd (Function.uncurry fun (u : U) (v : V) => f (ipGadgetOn J u.1.1 v.1.1))
        (Function.uncurry (liftedWitnessMatrix U V ψ)) := by
  let μX : FinDist (J → BitString b) := (FinDist.uniformOfFinset U hU).map Prod.fst
  let μY : FinDist (J → BitString b) := (FinDist.uniformOfFinset V hV).map Prod.fst
  let Dg : FinDist (J → Bool) := (μX.prod μY).map fun p => ipGadgetOn J p.1 p.2
  have hn18 : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_le : (n : ℝ) ^ (-2 : ℤ) ≤ 1 / 324 := by
    rw [_root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hclose (z : J → Bool) : |(2 : ℝ) ^ J.card * Dg.prob z - 1| ≤ 1 / 324 := by
    have hpu := pointwise_uniform (by omega : 2 ≤ n) hb J
      (by norm_num : (1.4 : ℝ) ≤ 99 / 100 + 99 / 100) hμX hμY z
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ J.card := by positivity
    have hmul : |(2 : ℝ) ^ J.card * Dg.prob z - 1| =
        (2 : ℝ) ^ J.card * |Dg.prob z - (2 : ℝ) ^ (-(J.card : ℤ))| := by
      conv_rhs =>
        rw [← abs_of_pos h2pos, ← abs_mul, mul_sub, _root_.zpow_neg, zpow_natCast,
          mul_inv_cancel₀ h2pos.ne']
    rw [hmul]
    calc (2 : ℝ) ^ J.card * |Dg.prob z - (2 : ℝ) ^ (-(J.card : ℤ))|
        ≤ (2 : ℝ) ^ J.card * ((n : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(J.card : ℤ))) :=
          mul_le_mul_of_nonneg_left hpu h2pos.le
      _ = (n : ℝ) ^ (-2 : ℤ) := by
          rw [_root_.zpow_neg (2 : ℝ), zpow_natCast]
          field_simp [h2pos.ne']
      _ ≤ 1 / 324 := hinv_le
  constructor
  · -- Part 1: `‖Ψ‖₁ ≤ 1.01`.
    have hl1_eq : l1Norm (Function.uncurry (liftedWitnessMatrix U V ψ)) =
        ∑ z : J → Bool, (2 : ℝ) ^ J.card * |ψ z| * Dg.prob z := by
      rw [l1Norm_eq_sum, Fintype.sum_prod_type]
      have habs : (∑ u : U, ∑ v : V, |liftedWitnessMatrix U V ψ u v|) =
          ∑ u : U, ∑ v : V,
            (2 : ℝ) ^ J.card / ((U.card : ℝ) * (V.card : ℝ)) * |ψ (ipGadgetOn J u.1.1 v.1.1)| := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [liftedWitnessMatrix, Matrix.of_apply, abs_mul]
        rw [abs_of_nonneg (by positivity)]
      exact habs.trans (sum_rectangle_eq_sum_gadgetDist U V hU hV fun z => |ψ z|)
    rw [hl1_eq]
    calc ∑ z : J → Bool, (2 : ℝ) ^ J.card * |ψ z| * Dg.prob z
        = ∑ z : J → Bool, |ψ z| * ((2 : ℝ) ^ J.card * Dg.prob z) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ z : J → Bool, |ψ z| * (101 / 100 : ℝ) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [(abs_le.mp (hclose z)).2]
      _ = l1Norm ψ * (101 / 100 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 101 / 100 := by rw [hψ1, one_mul]
  · -- Part 2: `⟨F, Ψ⟩ ≥ 0.33`.
    have hip_eq :
        innerProd (Function.uncurry fun (u : U) (v : V) => f (ipGadgetOn J u.1.1 v.1.1))
          (Function.uncurry (liftedWitnessMatrix U V ψ)) =
        ∑ z : J → Bool, (2 : ℝ) ^ J.card * (f z * ψ z) * Dg.prob z := by
      rw [innerProd_eq_sum, Fintype.sum_prod_type]
      have hterm : (∑ u : U, ∑ v : V,
            f (ipGadgetOn J u.1.1 v.1.1) * liftedWitnessMatrix U V ψ u v) =
          ∑ u : U, ∑ v : V,
            (2 : ℝ) ^ J.card / ((U.card : ℝ) * (V.card : ℝ)) *
              (f (ipGadgetOn J u.1.1 v.1.1) * ψ (ipGadgetOn J u.1.1 v.1.1)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [liftedWitnessMatrix, Matrix.of_apply]; ring
      exact hterm.trans (sum_rectangle_eq_sum_gadgetDist U V hU hV fun z => f z * ψ z)
    rw [hip_eq]
    have hdiff_eq :
        (∑ z : J → Bool, (2 : ℝ) ^ J.card * (f z * ψ z) * Dg.prob z) - innerProd f ψ =
        ∑ z : J → Bool, f z * ψ z * ((2 : ℝ) ^ J.card * Dg.prob z - 1) := by
      rw [innerProd_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have herr :
        |∑ z : J → Bool, f z * ψ z * ((2 : ℝ) ^ J.card * Dg.prob z - 1)| ≤ 1 / 324 := by
      calc |∑ z : J → Bool, f z * ψ z * ((2 : ℝ) ^ J.card * Dg.prob z - 1)|
          ≤ ∑ z : J → Bool, |f z * ψ z * ((2 : ℝ) ^ J.card * Dg.prob z - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : J → Bool, |ψ z| * (1 / 324 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_mul, hf.abs_eq_one z, one_mul]
            exact mul_le_mul_of_nonneg_left (hclose z) (abs_nonneg _)
        _ = l1Norm ψ * (1 / 324 : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 324 := by rw [hψ1, one_mul]
    linarith [(abs_le.mp herr).1]

/-! ### Proposition 3.4: Counting valid pairs (`prop:count_valid`) -/

/-- **Proposition 3.4 (`prop:count_valid`)**: The number of valid pairs
`(w₁, w₂) ∈ Λ^{S₁ ∪ T₂} × Λ^{S₂ ∪ T₁}` is at most
`2^(b (|S₁ ∪ T₂| + |S₂ ∪ T₁|)) · 2^(-b (|S₁| + |T₁| + |S₂| + |T₂|) / 4)`. -/
theorem count_valid {ι : Type*} [DecidableEq ι] (b : ℕ) (S₁ T₁ S₂ T₂ : Finset ι) :
    ((Finset.univ.filter fun p : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) =>
        IsValidPair S₁ T₁ S₂ T₂ p.1 p.2).card : ℝ) ≤
      (2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
        (2 : ℝ) ^ (-((b : ℝ) *
          ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)) / 4)) := by
  classical
  let A := (S₁ ∩ T₁) ∪ (S₂ ∩ T₂)
  let B := (S₁ \ T₁) ∪ (T₂ \ S₂)
  let C := (T₁ \ S₁) ∪ (S₂ \ T₂)
  -- Key set identity: `A ∪ C = S₂ ∪ T₁`.
  have hAC : A ∪ C = S₂ ∪ T₁ := by
    ext i; simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hBsub : B ⊆ S₁ ∪ T₂ := by
    intro i hi; simp only [B, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
  have hBunion : B ∪ (S₂ ∪ T₁) = S₁ ∪ T₁ ∪ S₂ ∪ T₂ := by
    ext i; simp only [B, Finset.mem_union, Finset.mem_sdiff]; tauto
  -- Step 1: for each `w₁`, there is at most one `w₂` making `(w₁, w₂)` valid.
  let validW₁ : Finset (↥(S₁ ∪ T₂) → BitString b) :=
    Finset.univ.filter fun w₁ =>
      ∀ i : ↥B, w₁ ⟨i.1, hBsub i.2⟩ = fun _ => false
  let validPairs := Finset.univ.filter
    fun p : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) =>
      IsValidPair S₁ T₁ S₂ T₂ p.1 p.2
  have hinj : ∀ p₁ ∈ validPairs, ∀ p₂ ∈ validPairs, p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1eq
    have hv₁ := (Finset.mem_filter.mp hp₁).2
    have hv₂ := (Finset.mem_filter.mp hp₂).2
    apply Prod.ext h1eq
    funext ⟨i, hi⟩
    have hiAC : i ∈ A ∪ C := hAC.symm ▸ hi
    rcases Finset.mem_union.mp hiAC with hiA | hiC
    · have h1 := hv₁.1 ⟨i, hiA⟩
      have h2 := hv₂.1 ⟨i, hiA⟩
      rw [← h1, ← h2, h1eq]
    · have h1 := hv₁.2.2 ⟨i, hiC⟩
      have h2 := hv₂.2.2 ⟨i, hiC⟩
      exact h1.trans h2.symm
  have hcard_le_w1 : validPairs.card ≤ validW₁.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) hinj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.1⟩
  -- Step 2: compute `validW₁.card = 2^(b * ((S₁ ∪ T₂) \ B).card)`.
  have hcard_w1 : validW₁.card = 2 ^ (b * ((S₁ ∪ T₂) \ B).card) := by
    let eqv : ↥validW₁ ≃ (↥((S₁ ∪ T₂) \ B) → BitString b) :=
      { toFun := fun w i => w.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
        invFun := fun f =>
          ⟨fun i => if h : i.1 ∈ B then (fun _ => false)
            else f ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [i.2]⟩⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; funext i
          have hw' := (Finset.mem_filter.mp hw).2
          by_cases h : i.1 ∈ B
          · simp only [h, ↓reduceDIte]; exact (hw' ⟨i.1, h⟩).symm
          · simp [h]
        right_inv := fun f => by
          funext i
          have hi : i.1 ∉ B := (Finset.mem_sdiff.mp i.2).2
          simp [hi] }
    rw [← Fintype.card_coe, Fintype.card_congr eqv]
    simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
  -- Step 3: `|B| + |S₂ ∪ T₁| ≥ |S₁ ∪ T₁ ∪ S₂ ∪ T₂| ≥ (|S₁| + |T₁| + |S₂| + |T₂|) / 4`.
  have hcard_union :
      (S₁.card + T₁.card + S₂.card + T₂.card : ℝ) / 4 ≤ (B.card : ℝ) + ((S₂ ∪ T₁).card : ℝ) := by
    have h4 : S₁.card + T₁.card + S₂.card + T₂.card ≤ 4 * (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card := by
      have h1 : S₁.card ≤ (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card :=
        Finset.card_le_card (by intro x hx; simp [hx])
      have h2 : T₁.card ≤ (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card :=
        Finset.card_le_card (by intro x hx; simp [hx])
      have h3 : S₂.card ≤ (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card :=
        Finset.card_le_card (by intro x hx; simp [hx])
      have h4' : T₂.card ≤ (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card :=
        Finset.card_le_card (by intro x hx; simp [hx])
      omega
    have hu : (S₁ ∪ T₁ ∪ S₂ ∪ T₂).card ≤ B.card + (S₂ ∪ T₁).card := by
      rw [← hBunion]; exact Finset.card_union_le B (S₂ ∪ T₁)
    have hnat : S₁.card + T₁.card + S₂.card + T₂.card ≤ 4 * (B.card + (S₂ ∪ T₁).card) :=
      h4.trans (Nat.mul_le_mul_left 4 hu)
    have hreal : (S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ) ≤
        4 * ((B.card : ℝ) + ((S₂ ∪ T₁).card : ℝ)) := by exact_mod_cast hnat
    linarith
  have hsdiff : ((S₁ ∪ T₂) \ B).card + B.card = (S₁ ∪ T₂).card :=
    Finset.card_sdiff_add_card_eq_card hBsub
  have hcast : (validPairs.card : ℝ) ≤ (2 : ℝ) ^ (b * ((S₁ ∪ T₂) \ B).card) := by
    exact_mod_cast hcard_le_w1.trans_eq hcard_w1
  refine hcast.trans ?_
  rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hsdiffR : (((S₁ ∪ T₂) \ B).card : ℝ) + (B.card : ℝ) = ((S₁ ∪ T₂).card : ℝ) := by
    exact_mod_cast hsdiff
  push_cast
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  nlinarith

/-! ### Proposition 3.3: Fourth-moment trace bound (`prop:bound_each_trace`) -/

/-- Orthogonality evaluation of the inner `y₁, y₂` sum (`equ:bound_valid_term`). -/
private theorem sum_y_prod_gadgetChi {ι : Type*} [DecidableEq ι] {b : ℕ}
    (S₁ T₁ S₂ T₂ : Finset ι)
    (x₁ x₁' : ↥(S₁ ∪ T₂) → BitString b) (x₂ x₂' : ↥(S₂ ∪ T₁) → BitString b) :
    let w₁ : ↥(S₁ ∪ T₂) → BitString b := fun i k => x₁ i k ^^ x₁' i k
    let w₂ : ↥(S₂ ∪ T₁) → BitString b := fun i k => x₂ i k ^^ x₂' i k
    (∑ y₁ : ↥(S₁ ∪ T₁) → BitString b, ∑ y₂ : ↥(S₂ ∪ T₂) → BitString b,
        ((∏ i : S₁, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
              (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
          (∏ i : T₁, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
              (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
          (∏ i : S₂, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
              (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
          (∏ i : T₂, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
              (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)))) *
        ((∏ i : S₁, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
              (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
          (∏ i : T₁, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
              (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
          (∏ i : S₂, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
              (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
          (∏ i : T₂, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
              (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩))))) =
      if IsValidPair S₁ T₁ S₂ T₂ w₁ w₂ then
        (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card))
      else 0 := by
  classical
  intro w₁ w₂
  -- Helper: `signVal (ipGadget u y) * signVal (ipGadget u' y) = signVal (ipGadget (u ⊕ u') y)`.
  have hxor (u u' y : BitString b) :
      signVal (ipGadget u y) * signVal (ipGadget u' y) =
        signVal (ipGadget (fun k => u k ^^ u' k) y) :=
    (signVal_ipGadget_add_left u u' y).symm
  -- Factor a single pair `(P, Q)` over `y : ↥(P ∪ Q) → BitString b`.
  have hfactor_one : ∀ (P Q : Finset ι)
      (a : ↥P → BitString b) (c : ↥Q → BitString b),
      (∑ y : ↥(P ∪ Q) → BitString b,
        (∏ i : P, signVal (ipGadget (a i) (y ⟨i.1, Finset.mem_union_left Q i.2⟩))) *
        (∏ i : Q, signVal (ipGadget (c i) (y ⟨i.1, Finset.mem_union_right P i.2⟩)))) =
      if (∀ (i : ι) (hP : i ∈ P) (hQ : i ∈ Q), a ⟨i, hP⟩ = c ⟨i, hQ⟩) ∧
         (∀ (i : ι) (hP : i ∈ P), i ∉ Q → a ⟨i, hP⟩ = fun _ => false) ∧
         (∀ (i : ι) (hQ : i ∈ Q), i ∉ P → c ⟨i, hQ⟩ = fun _ => false)
      then (2 : ℝ) ^ (b * (P ∪ Q).card) else 0 := by
    intro P Q a c
    let vec (i : ↥(P ∪ Q)) : BitString b :=
      if hP : i.1 ∈ P then
        if hQ : i.1 ∈ Q then (fun k => a ⟨i.1, hP⟩ k ^^ c ⟨i.1, hQ⟩ k)
        else a ⟨i.1, hP⟩
      else c ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hP⟩
    have hprod_eq (y : ↥(P ∪ Q) → BitString b) :
        (∏ i : P, signVal (ipGadget (a i) (y ⟨i.1, Finset.mem_union_left Q i.2⟩))) *
        (∏ i : Q, signVal (ipGadget (c i) (y ⟨i.1, Finset.mem_union_right P i.2⟩))) =
        ∏ i : ↥(P ∪ Q), signVal (ipGadget (vec i) (y i)) := by
      have hP_ext :
          (∏ i : P, signVal (ipGadget (a i) (y ⟨i.1, Finset.mem_union_left Q i.2⟩))) =
          ∏ i : ↥(P ∪ Q),
            if hP : i.1 ∈ P then signVal (ipGadget (a ⟨i.1, hP⟩) (y i)) else 1 := by
        rw [← Finset.prod_subset
          (Finset.subset_univ (Finset.univ.filter fun i : ↥(P ∪ Q) => i.1 ∈ P))
          (fun i _ hi => by
            have hi' : i.1 ∉ P := by simpa [Finset.mem_filter] using hi
            simp [hi'])]
        refine Finset.prod_bij (fun i _ => ⟨i.1, Finset.mem_union_left Q i.2⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
        · intro i₁ _ i₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : ↥(P ∪ Q) → ι) h)
        · intro j hj
          have hjP : j.1 ∈ P := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hjP⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro i _; simp [i.2]
      have hQ_ext :
          (∏ i : Q, signVal (ipGadget (c i) (y ⟨i.1, Finset.mem_union_right P i.2⟩))) =
          ∏ i : ↥(P ∪ Q),
            if hQ : i.1 ∈ Q then signVal (ipGadget (c ⟨i.1, hQ⟩) (y i)) else 1 := by
        rw [← Finset.prod_subset
          (Finset.subset_univ (Finset.univ.filter fun i : ↥(P ∪ Q) => i.1 ∈ Q))
          (fun i _ hi => by
            have hi' : i.1 ∉ Q := by simpa [Finset.mem_filter] using hi
            simp [hi'])]
        refine Finset.prod_bij (fun i _ => ⟨i.1, Finset.mem_union_right P i.2⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
        · intro i₁ _ i₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : ↥(P ∪ Q) → ι) h)
        · intro j hj
          have hjQ : j.1 ∈ Q := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hjQ⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro i _; simp [i.2]
      rw [hP_ext, hQ_ext, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hP : i.1 ∈ P <;> by_cases hQ : i.1 ∈ Q
      · simp only [vec, hP, hQ, ↓reduceDIte]
        exact hxor (a ⟨i.1, hP⟩) (c ⟨i.1, hQ⟩) (y i)
      · simp [vec, hP, hQ]
      · simp [vec, hP, hQ]
      · exact absurd (Finset.mem_union.mp i.2) (by tauto)
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (i : ↥(P ∪ Q)) (v : BitString b) => signVal (ipGadget (vec i) v))]
    simp_rw [sum_signVal_ipGadget]
    rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    have h0 : (0 : BitString b) = fun _ => false := rfl
    have hiff : (∀ i ∈ (Finset.univ : Finset ↥(P ∪ Q)), vec i = 0) ↔
        ((∀ (i : ι) (hP : i ∈ P) (hQ : i ∈ Q), a ⟨i, hP⟩ = c ⟨i, hQ⟩) ∧
         (∀ (i : ι) (hP : i ∈ P), i ∉ Q → a ⟨i, hP⟩ = fun _ => false) ∧
         (∀ (i : ι) (hQ : i ∈ Q), i ∉ P → c ⟨i, hQ⟩ = fun _ => false)) := by
      have hxor_eq (u v : BitString b) : (fun k => u k ^^ v k) = 0 ↔ u = v := by
        rw [h0]
        constructor
        · intro h; funext k
          have hk := congrFun h k
          cases h1 : u k <;> cases h2 : v k <;> simp [h1, h2] at hk ⊢
        · rintro rfl; funext k; simp
      constructor
      · intro h
        refine ⟨fun i hP hQ => ?_, fun i hP hQ => ?_, fun i hQ hP => ?_⟩
        · have hi := h ⟨i, Finset.mem_union_left Q hP⟩ (Finset.mem_univ _)
          simp only [vec, hP, hQ, ↓reduceDIte] at hi
          exact (hxor_eq _ _).mp hi
        · have hi := h ⟨i, Finset.mem_union_left Q hP⟩ (Finset.mem_univ _)
          simp only [vec, hP, hQ, ↓reduceDIte, h0] at hi
          exact hi
        · have hi := h ⟨i, Finset.mem_union_right P hQ⟩ (Finset.mem_univ _)
          simp only [vec, hP, ↓reduceDIte, h0] at hi
          exact hi
      · rintro ⟨hPQ, hP0, hQ0⟩ i _
        by_cases hP : i.1 ∈ P <;> by_cases hQ : i.1 ∈ Q
        · simp only [vec, hP, hQ, ↓reduceDIte]
          exact (hxor_eq _ _).mpr (hPQ i.1 hP hQ)
        · simp only [vec, hP, hQ, ↓reduceDIte, h0]; exact hP0 i.1 hP hQ
        · simp only [vec, hP, ↓reduceDIte, h0]; exact hQ0 i.1 hQ hP
        · exact absurd (Finset.mem_union.mp i.2) (by tauto)
    simp only [hiff]
  -- Rewrite the double sum as a product of two independent sums over `y₁` and `y₂`.
  have hterm (y₁ : ↥(S₁ ∪ T₁) → BitString b) (y₂ : ↥(S₂ ∪ T₂) → BitString b) :
      ((∏ i : S₁, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
        (∏ i : T₁, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
        (∏ i : S₂, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
        (∏ i : T₂, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)))) *
      ((∏ i : S₁, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
        (∏ i : T₁, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
        (∏ i : S₂, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
        (∏ i : T₂, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)))) =
      ((∏ i : S₁, signVal (ipGadget (w₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
        (∏ i : T₁, signVal (ipGadget (w₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
            (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)))) *
      ((∏ i : S₂, signVal (ipGadget (w₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
        (∏ i : T₂, signVal (ipGadget (w₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
            (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)))) := by
    have hp1 : (∏ i : S₁, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
        (∏ i : S₁, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) =
        ∏ i : S₁, signVal (ipGadget (w₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hxor _ _ _
    have hp2 : (∏ i : T₁, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
        (∏ i : T₁, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) =
        ∏ i : T₁, signVal (ipGadget (w₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hxor _ _ _
    have hp3 : (∏ i : S₂, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
        (∏ i : S₂, signVal (ipGadget (x₂' ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) =
        ∏ i : S₂, signVal (ipGadget (w₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hxor _ _ _
    have hp4 : (∏ i : T₂, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩))) *
        (∏ i : T₂, signVal (ipGadget (x₁' ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩))) =
        ∏ i : T₂, signVal (ipGadget (w₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hxor _ _ _
    rw [← hp1, ← hp2, ← hp3, ← hp4]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor_one S₁ T₁ (fun i => w₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
        (fun i => w₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩),
      hfactor_one S₂ T₂ (fun i => w₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
        (fun i => w₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)]
  dsimp only
  have hvalid_iff :
      ((∀ (i : ι) (hP : i ∈ S₁) (hQ : i ∈ T₁),
          w₁ ⟨i, Finset.mem_union_left T₂ hP⟩ = w₂ ⟨i, Finset.mem_union_right S₂ hQ⟩) ∧
       (∀ (i : ι) (hP : i ∈ S₁), i ∉ T₁ → w₁ ⟨i, Finset.mem_union_left T₂ hP⟩ = fun _ => false) ∧
       (∀ (i : ι) (hQ : i ∈ T₁), i ∉ S₁ → w₂ ⟨i, Finset.mem_union_right S₂ hQ⟩ = fun _ => false)) ∧
      ((∀ (i : ι) (hP : i ∈ S₂) (hQ : i ∈ T₂),
          w₂ ⟨i, Finset.mem_union_left T₁ hP⟩ = w₁ ⟨i, Finset.mem_union_right S₁ hQ⟩) ∧
       (∀ (i : ι) (hP : i ∈ S₂), i ∉ T₂ → w₂ ⟨i, Finset.mem_union_left T₁ hP⟩ = fun _ => false) ∧
       (∀ (i : ι) (hQ : i ∈ T₂), i ∉ S₂ → w₁ ⟨i, Finset.mem_union_right S₁ hQ⟩ = fun _ => false)) ↔
      IsValidPair S₁ T₁ S₂ T₂ w₁ w₂ := by
    constructor
    · rintro ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩⟩
      refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
      · rcases Finset.mem_union.mp hi with hi1 | hi2
        · obtain ⟨hS₁, hT₁⟩ := Finset.mem_inter.mp hi1
          exact h11 i hS₁ hT₁
        · obtain ⟨hS₂, hT₂⟩ := Finset.mem_inter.mp hi2
          exact (h21 i hS₂ hT₂).symm
      · rcases Finset.mem_union.mp hi with hi1 | hi2
        · obtain ⟨hS₁, hT₁⟩ := Finset.mem_sdiff.mp hi1; exact h12 i hS₁ hT₁
        · obtain ⟨hT₂, hS₂⟩ := Finset.mem_sdiff.mp hi2; exact h23 i hT₂ hS₂
      · rcases Finset.mem_union.mp hi with hi1 | hi2
        · obtain ⟨hT₁, hS₁⟩ := Finset.mem_sdiff.mp hi1; exact h13 i hT₁ hS₁
        · obtain ⟨hS₂, hT₂⟩ := Finset.mem_sdiff.mp hi2; exact h22 i hS₂ hT₂
    · rintro ⟨hA, hB, hC⟩
      refine ⟨⟨fun i hS₁ hT₁ =>
          hA ⟨i, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS₁, hT₁⟩)⟩,
        fun i hS₁ hT₁ =>
          hB ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS₁, hT₁⟩)⟩,
        fun i hT₁ hS₁ =>
          hC ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hT₁, hS₁⟩)⟩⟩,
        ⟨fun i hS₂ hT₂ =>
          (hA ⟨i, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hS₂, hT₂⟩)⟩).symm,
        fun i hS₂ hT₂ =>
          hC ⟨i, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hS₂, hT₂⟩)⟩,
        fun i hT₂ hS₂ =>
          hB ⟨i, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hT₂, hS₂⟩)⟩⟩⟩
  by_cases hv : IsValidPair S₁ T₁ S₂ T₂ w₁ w₂
  · obtain ⟨h1, h2⟩ := hvalid_iff.mpr hv
    simp only [hv, ↓reduceIte]
    split_ifs <;> rw [← pow_add, ← mul_add]
  · simp only [hv, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (hvalid_iff.mp ⟨h1, h2⟩) hv
    · simp
    · simp
    · simp

/-- **Proposition 3.3 (`prop:bound_each_trace`)**: If `X, Y ∈ Λ^J` are `0.99`-dense marginals of
the uniform distributions on nonempty `U ⊆ Λ^J × α`, `V ⊆ Λ^J × β`, then for any subsets
`S₁, T₁, S₂, T₂ ⊆ J`,
`|tr(M_{S₁} M_{T₁}ᵀ M_{S₂} M_{T₂}ᵀ)| / |R|² ≤ 2^(-0.11 b (|S₁| + |T₁| + |S₂| + |T₂|))`. -/
theorem bound_each_trace {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {b : ℕ} {J S₁ T₁ S₂ T₂ : Finset ι}
    (hS₁ : S₁ ⊆ J) (hT₁ : T₁ ⊆ J) (hS₂ : S₂ ⊆ J) (hT₂ : T₂ ⊆ J)
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hμX : ((FinDist.uniformOfFinset U hU).map Prod.fst).IsDense (99 / 100 : ℝ))
    (hμY : ((FinDist.uniformOfFinset V hV).map Prod.fst).IsDense (99 / 100 : ℝ)) :
    |Matrix.trace (gadgetCharMatrix hS₁ U V * (gadgetCharMatrix hT₁ U V)ᵀ *
        gadgetCharMatrix hS₂ U V * (gadgetCharMatrix hT₂ U V)ᵀ)| /
        (((U.card : ℝ) * (V.card : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) *
        ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)))) := by
  classical
  let μX : FinDist (J → BitString b) := (FinDist.uniformOfFinset U hU).map Prod.fst
  let μY : FinDist (J → BitString b) := (FinDist.uniformOfFinset V hV).map Prod.fst
  have hS₁T₂ : S₁ ∪ T₂ ⊆ J := Finset.union_subset hS₁ hT₂
  have hS₂T₁ : S₂ ∪ T₁ ⊆ J := Finset.union_subset hS₂ hT₁
  have hS₁T₁ : S₁ ∪ T₁ ⊆ J := Finset.union_subset hS₁ hT₁
  have hS₂T₂ : S₂ ∪ T₂ ⊆ J := Finset.union_subset hS₂ hT₂
  let pX : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) → ℝ :=
    ((μX.marginal hS₁T₂).prod (μX.marginal hS₂T₁)).prob
  let pY : (↥(S₁ ∪ T₁) → BitString b) × (↥(S₂ ∪ T₂) → BitString b) → ℝ :=
    ((μY.marginal hS₁T₁).prod (μY.marginal hS₂T₂)).prob
  let M : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) →
      (↥(S₁ ∪ T₁) → BitString b) × (↥(S₂ ∪ T₂) → BitString b) → ℝ :=
    fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ =>
      (∏ i : S₁, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_left T₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_left T₁ i.2⟩))) *
      (∏ i : T₁, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)
          (y₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩))) *
      (∏ i : S₂, signVal (ipGadget (x₂ ⟨i.1, Finset.mem_union_left T₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_left T₂ i.2⟩))) *
      (∏ i : T₂, signVal (ipGadget (x₁ ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
          (y₂ ⟨i.1, Finset.mem_union_right S₂ i.2⟩)))
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  -- Step 1: Express `tr(...) / |R|²` as `∑ x₁₂, ∑ y₁₂, pX x₁₂ * pY y₁₂ * M x₁₂ y₁₂`.
  have htrace_eq :
      Matrix.trace (gadgetCharMatrix hS₁ U V * (gadgetCharMatrix hT₁ U V)ᵀ *
          gadgetCharMatrix hS₂ U V * (gadgetCharMatrix hT₂ U V)ᵀ) /
          (((U.card : ℝ) * (V.card : ℝ)) ^ 2) =
        ∑ x₁₂, ∑ y₁₂, pX x₁₂ * pY y₁₂ * M x₁₂ y₁₂ := by
    have hexp_lhs :
        Matrix.trace (gadgetCharMatrix hS₁ U V * (gadgetCharMatrix hT₁ U V)ᵀ *
            gadgetCharMatrix hS₂ U V * (gadgetCharMatrix hT₂ U V)ᵀ) /
            (((U.card : ℝ) * (V.card : ℝ)) ^ 2) =
        ∑ u₁ : U, ∑ u₂ : U, ∑ v₁ : V, ∑ v₂ : V,
          (U.card : ℝ)⁻¹ * (U.card : ℝ)⁻¹ * (V.card : ℝ)⁻¹ * (V.card : ℝ)⁻¹ *
            M (FinDist.restrictVec hS₁T₂ u₁.1.1, FinDist.restrictVec hS₂T₁ u₂.1.1)
              (FinDist.restrictVec hS₁T₁ v₁.1.1, FinDist.restrictVec hS₂T₂ v₂.1.1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        gadgetCharMatrix, Matrix.of_apply, gadgetChi, Finset.sum_div]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      simp_rw [Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, u₂]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun v₂ _ => ?_
      simp only [M, FinDist.restrictVec_apply]
      field_simp [hUpos.ne', hVpos.ne']
    have hμ_unif_X (f : (J → BitString b) → ℝ) :
        ∑ x : J → BitString b, μX.prob x * f x = ∑ u : U, (U.card : ℝ)⁻¹ * f u.1.1 := by
      dsimp only [μX]
      rw [FinDist.sum_map_mul, Finset.sum_coe_sort U (fun p => (U.card : ℝ)⁻¹ * f p.1)]
      simp only [FinDist.uniformOfFinset_prob, ite_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hμ_unif_Y (f : (J → BitString b) → ℝ) :
        ∑ y : J → BitString b, μY.prob y * f y = ∑ v : V, (V.card : ℝ)⁻¹ * f v.1.1 := by
      dsimp only [μY]
      rw [FinDist.sum_map_mul, Finset.sum_coe_sort V (fun p => (V.card : ℝ)⁻¹ * f p.1)]
      simp only [FinDist.uniformOfFinset_prob, ite_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hexp_lhs]
    -- Collapse the four marginals on the RHS back to `u₁, u₂, v₁, v₂`.
    symm
    calc ∑ x₁₂, ∑ y₁₂, pX x₁₂ * pY y₁₂ * M x₁₂ y₁₂
        = ∑ x₁ : ↥(S₁ ∪ T₂) → BitString b, (μX.marginal hS₁T₂).prob x₁ *
            ∑ x₂ : ↥(S₂ ∪ T₁) → BitString b, (μX.marginal hS₂T₁).prob x₂ *
              ∑ y₁ : ↥(S₁ ∪ T₁) → BitString b, (μY.marginal hS₁T₁).prob y₁ *
                ∑ y₂ : ↥(S₂ ∪ T₂) → BitString b, (μY.marginal hS₂T₂).prob y₂ *
                  M (x₁, x₂) (y₁, y₂) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y₂ _ => by
            simp only [pX, pY, FinDist.prod_prob]; ring
      _ = ∑ u₁ : U, (U.card : ℝ)⁻¹ *
            ∑ u₂ : U, (U.card : ℝ)⁻¹ *
              ∑ v₁ : V, (V.card : ℝ)⁻¹ *
                ∑ v₂ : V, (V.card : ℝ)⁻¹ *
                  M (FinDist.restrictVec hS₁T₂ u₁.1.1, FinDist.restrictVec hS₂T₁ u₂.1.1)
                    (FinDist.restrictVec hS₁T₁ v₁.1.1, FinDist.restrictVec hS₂T₂ v₂.1.1) := by
          simp_rw [FinDist.sum_marginal_mul]
          rw [hμ_unif_X]
          refine Finset.sum_congr rfl fun u₁ _ => ?_; congr 1
          rw [hμ_unif_X]
          refine Finset.sum_congr rfl fun u₂ _ => ?_; congr 1
          rw [hμ_unif_Y]
          refine Finset.sum_congr rfl fun v₁ _ => ?_; congr 1
          rw [hμ_unif_Y]
      _ = _ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
            Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring
  rw [show |Matrix.trace (gadgetCharMatrix hS₁ U V * (gadgetCharMatrix hT₁ U V)ᵀ *
        gadgetCharMatrix hS₂ U V * (gadgetCharMatrix hT₂ U V)ᵀ)| /
        (((U.card : ℝ) * (V.card : ℝ)) ^ 2) =
      |Matrix.trace (gadgetCharMatrix hS₁ U V * (gadgetCharMatrix hT₁ U V)ᵀ *
        gadgetCharMatrix hS₂ U V * (gadgetCharMatrix hT₂ U V)ᵀ) /
        (((U.card : ℝ) * (V.card : ℝ)) ^ 2)| by
      rw [abs_div, abs_of_pos (sq_pos_of_pos (mul_pos hUpos hVpos))], htrace_eq]
  -- Step 2: Cauchy–Schwarz on `y₁₂`.
  have hcs : |∑ x₁₂, ∑ y₁₂, pX x₁₂ * pY y₁₂ * M x₁₂ y₁₂| ≤
      √(∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2) * √(∑ y₁₂, pY y₁₂ ^ 2) := by
    have hrearr : (∑ x₁₂, ∑ y₁₂, pX x₁₂ * pY y₁₂ * M x₁₂ y₁₂) =
        ∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) * pY y₁₂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁₂ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrearr]
    calc |∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) * pY y₁₂|
        ≤ ∑ y₁₂, |(∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) * pY y₁₂| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y₁₂, |∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂| * |pY y₁₂| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ √(∑ y₁₂, |∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂| ^ 2) * √(∑ y₁₂, |pY y₁₂| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √(∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2) * √(∑ y₁₂, pY y₁₂ ^ 2) := by
          simp_rw [sq_abs]
  -- Step 3: Bound `∑ y₁₂, pY y₁₂ ^ 2 ≤ 2^(-0.99 b (|S₁ ∪ T₁| + |S₂ ∪ T₂|))`.
  have hpY_bound : ∑ y₁₂, pY y₁₂ ^ 2 ≤
      (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₁).card : ℝ) + ((S₂ ∪ T₂).card : ℝ)))) := by
    refine FinDist.sum_prob_sq_le ((μY.marginal hS₁T₁).prod (μY.marginal hS₂T₂)) fun ⟨y₁, y₂⟩ => ?_
    rw [FinDist.prod_prob]
    calc (μY.marginal hS₁T₁).prob y₁ * (μY.marginal hS₂T₂).prob y₂
        ≤ (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * ((S₁ ∪ T₁).card : ℝ))) *
            (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * ((S₂ ∪ T₂).card : ℝ))) :=
          mul_le_mul (hμY (S₁ ∪ T₁) hS₁T₁ y₁) (hμY (S₂ ∪ T₂) hS₂T₂ y₂)
            (FinDist.prob_nonneg _ _) (by positivity)
      _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  -- Step 4: Bound `∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂)^2`.
  have hpX_max (x₁₂ : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) :
      pX x₁₂ ≤
        (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) *
          (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ)))) := by
    dsimp only [pX]
    rw [FinDist.prod_prob]
    calc (μX.marginal hS₁T₂).prob x₁₂.1 * (μX.marginal hS₂T₁).prob x₁₂.2
        ≤ (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * ((S₁ ∪ T₂).card : ℝ))) *
            (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * ((S₂ ∪ T₁).card : ℝ))) :=
          mul_le_mul (hμX (S₁ ∪ T₂) hS₁T₂ x₁₂.1) (hμX (S₂ ∪ T₁) hS₂T₁ x₁₂.2)
            (FinDist.prob_nonneg _ _) (by positivity)
      _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hnormX_sq :
      ∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2 ≤
        (2 : ℝ) ^ ((2 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ))) *
        (2 : ℝ) ^ (-((b : ℝ) *
          ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)) / 4)) *
        (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) := by
    have hexpand :
        (∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2) =
        ∑ x₁₂, ∑ x₁₂', pX x₁₂ * pX x₁₂' * (∑ y₁₂, M x₁₂ y₁₂ * M x₁₂' y₁₂) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁₂' _ => ?_
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexpand]
    -- Evaluate `∑ y₁₂, M x₁₂ y₁₂ * M x₁₂' y₁₂` via `sum_y_prod_gadgetChi`.
    let xorPair : ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) →
        ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) →
        ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) :=
      fun a c => (fun i k => a.1 i k ^^ c.1 i k, fun i k => a.2 i k ^^ c.2 i k)
    have hinner (x₁₂ x₁₂' : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) :
        ∑ y₁₂, M x₁₂ y₁₂ * M x₁₂' y₁₂ =
          if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
            (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card))
          else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_y_prod_gadgetChi S₁ T₁ S₂ T₂ x₁₂.1 x₁₂'.1 x₁₂.2 x₁₂'.2
    simp_rw [hinner]
    set cX : ℝ :=
      (2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ))))
    have hle1 :
        (∑ x₁₂, ∑ x₁₂', pX x₁₂ * pX x₁₂' *
          if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
            (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) else 0) ≤
        cX ^ 2 * (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) *
          ∑ x₁₂, ∑ x₁₂',
            if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
              (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x₁₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x₁₂' _ => ?_
      split_ifs
      · rw [mul_one, sq]
        have hp : pX x₁₂ * pX x₁₂' ≤ cX * cX :=
          mul_le_mul (hpX_max x₁₂) (hpX_max x₁₂') (FinDist.prob_nonneg _ _) (by positivity)
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      · simp
    -- Re-index `x₁₂' ↦ xorPair x₁₂ x₁₂'` (a bijection for fixed `x₁₂`!).
    have hcount_pairs :
        (∑ x₁₂ : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b),
          ∑ x₁₂' : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b),
            if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
              (1 : ℝ) else 0) =
        (2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
          ((Finset.univ.filter fun w : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) =>
            IsValidPair S₁ T₁ S₂ T₂ w.1 w.2).card : ℝ) := by
      have hfix (x₁₂ : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) :
          (∑ x₁₂',
            if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
              (1 : ℝ) else 0) =
          ((Finset.univ.filter fun w : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) =>
            IsValidPair S₁ T₁ S₂ T₂ w.1 w.2).card : ℝ) := by
        let eqv : ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) ≃
            ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) :=
          { toFun := xorPair x₁₂
            invFun := xorPair x₁₂
            left_inv := fun c => by
              apply Prod.ext <;> funext i k <;> simp [xorPair]
            right_inv := fun c => by
              apply Prod.ext <;> funext i k <;> simp [xorPair] }
        rw [Fintype.sum_equiv eqv
          (fun x₁₂' =>
            if IsValidPair S₁ T₁ S₂ T₂ (xorPair x₁₂ x₁₂').1 (xorPair x₁₂ x₁₂').2 then
              (1 : ℝ) else 0)
          (fun w => if IsValidPair S₁ T₁ S₂ T₂ w.1 w.2 then (1 : ℝ) else 0)
          (fun _ => rfl), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hcard_dom :
          Fintype.card ((↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b)) =
          2 ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_mul, mul_add, pow_add]
      exact_mod_cast hcard_dom
    calc _ ≤ cX ^ 2 * (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) *
            ((2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
              ((Finset.univ.filter
                fun w : (↥(S₁ ∪ T₂) → BitString b) × (↥(S₂ ∪ T₁) → BitString b) =>
                  IsValidPair S₁ T₁ S₂ T₂ w.1 w.2).card : ℝ)) := by
          rw [← hcount_pairs]; exact hle1
      _ ≤ cX ^ 2 * (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) *
            ((2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
              ((2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
                (2 : ℝ) ^ (-((b : ℝ) * ((S₁.card : ℝ) + (T₁.card : ℝ) +
                  (S₂.card : ℝ) + (T₂.card : ℝ)) / 4)))) := by
          gcongr
          exact count_valid b S₁ T₁ S₂ T₂
      _ = _ := by
          have hcX2 : cX ^ 2 * (2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) *
              (2 : ℝ) ^ (b * ((S₁ ∪ T₂).card + (S₂ ∪ T₁).card)) =
              (2 : ℝ) ^ ((2 / 100 : ℝ) * (b : ℝ) *
                (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ))) := by
            dsimp only [cX]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          linear_combination
            (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)) *
            (2 : ℝ) ^ (-((b : ℝ) * ((S₁.card : ℝ) + (T₁.card : ℝ) +
              (S₂.card : ℝ) + (T₂.card : ℝ)) / 4)) * hcX2
  -- Step 5: Combine the two square roots and compare exponents.
  have hsqrt_pow (e : ℝ) : √((2 : ℝ) ^ e) = (2 : ℝ) ^ (e / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
  have hprod_le :
      √(∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2) * √(∑ y₁₂, pY y₁₂ ^ 2) ≤
        (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) *
          ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)))) := by
    calc √(∑ y₁₂, (∑ x₁₂, pX x₁₂ * M x₁₂ y₁₂) ^ 2) * √(∑ y₁₂, pY y₁₂ ^ 2)
        ≤ √((2 : ℝ) ^ ((2 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ))) *
              (2 : ℝ) ^ (-((b : ℝ) *
                ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)) / 4)) *
              (2 : ℝ) ^ (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card))) *
            √((2 : ℝ) ^ (-((99 / 100 : ℝ) * (b : ℝ) *
              (((S₁ ∪ T₁).card : ℝ) + ((S₂ ∪ T₂).card : ℝ))))) := by
          gcongr
      _ = (2 : ℝ) ^ (((2 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₂).card : ℝ) + ((S₂ ∪ T₁).card : ℝ)) +
            (1 / 100 : ℝ) * (b : ℝ) * (((S₁ ∪ T₁).card : ℝ) + ((S₂ ∪ T₂).card : ℝ)) -
            (b : ℝ) *
              ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)) / 4) / 2) := by
          rw [← Real.sqrt_mul (by positivity),
            ← Real.rpow_natCast (2 : ℝ) (b * ((S₁ ∪ T₁).card + (S₂ ∪ T₂).card)),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsqrt_pow]
          congr 1; push_cast; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h12 : ((S₁ ∪ T₂).card : ℝ) ≤ (S₁.card : ℝ) + (T₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ T₂
          have h21 : ((S₂ ∪ T₁).card : ℝ) ≤ (S₂.card : ℝ) + (T₁.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₂ T₁
          have h11 : ((S₁ ∪ T₁).card : ℝ) ≤ (S₁.card : ℝ) + (T₁.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ T₁
          have h22 : ((S₂ ∪ T₂).card : ℝ) ≤ (S₂.card : ℝ) + (T₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₂ T₂
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          nlinarith
  exact hcs.trans hprod_le

/-! ### Spectral norm vs. fourth-moment trace and Lemma 3.3 (`lem:bound_spectral_norm`) -/

/-- `Matrix.toEuclideanLin` sends matrix multiplication to linear map composition. -/
private theorem toEuclideanLin_mul_eq {X Y Z : Type*} [Finite X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (M : Matrix X Y ℝ) (N : Matrix Y Z ℝ) :
    Matrix.toEuclideanLin (M * N) = Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N := by
  obtain ⟨_⟩ := nonempty_fintype X
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun Z ℝ).toBasis
    (EuclideanSpace.basisFun Y ℝ).toBasis (EuclideanSpace.basisFun X ℝ).toBasis M N

/-- Spectral norm is bounded by the fourth root of the fourth-moment trace:
`‖A‖ ^ 4 ≤ tr((A Aᵀ)²)` for any real matrix `A : Matrix U V ℝ`. -/
private theorem l2OpNorm_pow_four_le_trace_sq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (A : Matrix U V ℝ) :
    ‖A‖ ^ 4 ≤ Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
  classical
  have htr_nonneg : 0 ≤ Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
    have hdiag : ∀ u : U, 0 ≤ ((A * Aᵀ) * (A * Aᵀ)) u u := fun u => by
      simp only [Matrix.mul_apply]
      refine Finset.sum_nonneg fun w _ => ?_
      have hsym : (∑ j, A w j * Aᵀ j u) = ∑ j, A u j * Aᵀ j w :=
        Finset.sum_congr rfl fun _ _ => by simp only [Matrix.transpose_apply]; ring
      rw [hsym]; exact mul_self_nonneg _
    exact Finset.sum_nonneg fun u _ => hdiag u
  -- Bound `‖A‖ ≤ (tr((A Aᵀ)²))^(1/4)` via `LinearMap.IsPositive.pow_le_re_trace_pow`.
  let B : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ U := Matrix.toEuclideanLin A
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := B.adjoint ∘ₗ B
  have hTpos : T.IsPositive := LinearMap.isPositive_adjoint_comp_self B
  have hT_eq : T = Matrix.toEuclideanLin (Aᵀ * A) := by
    have hadj : B.adjoint = Matrix.toEuclideanLin Aᴴ :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
    change B.adjoint ∘ₗ B = _
    rw [hadj]
    change Matrix.toEuclideanLin Aᴴ ∘ₗ Matrix.toEuclideanLin A = _
    rw [← toEuclideanLin_mul_eq, Matrix.conjTranspose_eq_transpose_of_trivial]
  have htrace_T2 : LinearMap.trace ℝ (EuclideanSpace ℝ V) (T ^ 2) =
      Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
    have hT2 : T ^ 2 = Matrix.toEuclideanLin ((Aᵀ * A) * (Aᵀ * A)) := by
      rw [sq, Module.End.mul_eq_comp, hT_eq, ← toEuclideanLin_mul_eq]
    rw [hT2]
    have hbase := LinearMap.trace_eq_matrix_trace ℝ
      (EuclideanSpace.basisFun V ℝ).toBasis (Matrix.toEuclideanLin ((Aᵀ * A) * (Aᵀ * A)))
    have htoMat : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis (Matrix.toEuclideanLin ((Aᵀ * A) * (Aᵀ * A))) =
        (Aᵀ * A) * (Aᵀ * A) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact LinearMap.toMatrix_toLin _ _ _
    rw [hbase, htoMat]
    -- Cyclic property of trace: `tr(Aᵀ A Aᵀ A) = tr(A Aᵀ A Aᵀ)`.
    calc Matrix.trace ((Aᵀ * A) * (Aᵀ * A))
        = Matrix.trace (Aᵀ * (A * Aᵀ * A)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A * Aᵀ * A) * Aᵀ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by simp only [Matrix.mul_assoc]
  have hop_le : ‖A‖ ≤ (Matrix.trace ((A * Aᵀ) * (A * Aᵀ))) ^ ((1 : ℝ) / 4) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℝ V := (‖v‖⁻¹) • v
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hinner : RCLike.re (inner ℝ u (T u)) = ‖B u‖ ^ 2 :=
        LinearMap.re_inner_adjoint_comp_self_apply B u
      have hpow4 : (‖B u‖ ^ 2) ^ 2 ≤ Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
        have h := hTpos.pow_le_re_trace_pow hu (sq_nonneg _) hinner.ge 2
        simpa only [RCLike.re_to_real, htrace_T2] using h
      have hBu_le : ‖B u‖ ≤ (Matrix.trace ((A * Aᵀ) * (A * Aᵀ))) ^ ((1 : ℝ) / 4) := by
        have h4 : ‖B u‖ ^ 4 ≤ Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
          calc ‖B u‖ ^ 4 = (‖B u‖ ^ 2) ^ 2 := by ring
            _ ≤ Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := hpow4
        calc ‖B u‖ = (‖B u‖ ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
          _ ≤ (Matrix.trace ((A * Aᵀ) * (A * Aᵀ))) ^ ((1 : ℝ) / 4) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              exact_mod_cast h4
      have hscale :
          ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := U) (n := V)).trans
              LinearMap.toContinuousLinearMap) A v‖ = ‖v‖ * ‖B u‖ := by
        change ‖B v‖ = ‖v‖ * ‖B u‖
        have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hvu]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hvn]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hBu_le hvn.le
  calc ‖A‖ ^ 4 ≤ ((Matrix.trace ((A * Aᵀ) * (A * Aᵀ))) ^ ((1 : ℝ) / 4)) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hop_le 4
    _ = Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htr_nonneg]; norm_num

/-- **Lemma 3.3 (`lem:bound_spectral_norm`, exponential form)**: Under the hypotheses of
Theorem 3.1 with `n ≥ 16`, `b ≥ 20 log₂ n`, `d ≥ 1`, `‖ψ‖₁ = 1`, and `ψ̂_S = 0` for `|S| < d`,
the lifted witness matrix satisfies `‖Ψ‖ · √|R| ≤ 2^(-0.055 b d)`. -/
theorem bound_spectral_norm_exp {n b d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hn : 16 ≤ n) (hd : 1 ≤ d)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (J : Finset (Fin n))
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hμX : ((FinDist.uniformOfFinset U hU).map Prod.fst).IsDense (99 / 100 : ℝ))
    (hμY : ((FinDist.uniformOfFinset V hV).map Prod.fst).IsDense (99 / 100 : ℝ))
    {ψ : (J → Bool) → ℝ} (hψ1 : l1Norm ψ = 1)
    (hψorth : ∀ S : Finset ↥J, S.card < d → fourierCoeff ψ S = 0) :
    ‖liftedWitnessMatrix U V ψ‖ * √((U.card : ℝ) * (V.card : ℝ)) ≤
      (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by
  classical
  set Ψ := liftedWitnessMatrix U V ψ
  set R : ℝ := (U.card : ℝ) * (V.card : ℝ)
  have hRpos : 0 < R := mul_pos (Nat.cast_pos.mpr hU.card_pos) (Nat.cast_pos.mpr hV.card_pos)
  -- Step 1: Fourier expansion `Ψ = (2^|J| / |R|) • ∑_{|S| ≥ d} ψ̂_S • M_S`.
  let highS : Finset (Finset ↥J) := Finset.univ.filter fun S : Finset ↥J => d ≤ S.card
  let matS (S : Finset ↥J) : Matrix ↥U ↥V ℝ :=
    gadgetCharMatrix (Finset.image_subset_iff.mpr fun i _ => i.2 : S.image Subtype.val ⊆ J) U V
  have hchi_eq (S : Finset ↥J) (x y : J → BitString b) :
      chi ℝ S (ipGadgetOn J x y) =
        gadgetChi (Finset.image_subset_iff.mpr fun i _ => i.2 : S.image Subtype.val ⊆ J) x y := by
    rw [chi_eq_prod_signVal, gadgetChi, ← Finset.prod_coe_sort S]
    refine Fintype.prod_equiv
      { toFun := fun i => ⟨i.1.1, Finset.mem_image_of_mem Subtype.val i.2⟩
        invFun := fun i =>
          ⟨⟨i.1, (Finset.image_subset_iff.mpr fun j _ => j.2) i.2⟩, by
            obtain ⟨j, hjS, hji⟩ := Finset.mem_image.mp i.2
            have heq : j = ⟨i.1, (Finset.image_subset_iff.mpr fun j _ => j.2) i.2⟩ :=
              Subtype.ext hji
            exact heq ▸ hjS⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl } _ _ fun _ => rfl
  have hΨ_exp : Ψ = ((2 : ℝ) ^ J.card / R) • ∑ S ∈ highS, fourierCoeff ψ S • matS S := by
    ext u v
    simp only [Ψ, liftedWitnessMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, matS, gadgetCharMatrix]
    congr 1
    rw [← sum_fourierCoeff_mul_chi ψ (ipGadgetOn J u.1.1 v.1.1)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ↥J))
      (fun S => d ≤ S.card)]
    have hlow : (∑ S ∈ (Finset.univ : Finset (Finset ↥J)).filter (fun S => ¬d ≤ S.card),
        fourierCoeff ψ S * chi ℝ S (ipGadgetOn J u.1.1 v.1.1)) = 0 :=
      Finset.sum_eq_zero fun S hS => by
        rw [hψorth S (not_le.mp (Finset.mem_filter.mp hS).2), zero_mul]
    rw [hlow, add_zero]
    exact Finset.sum_congr rfl fun S _ => by rw [hchi_eq S]
  -- Step 2: `|fourierCoeff ψ S| ≤ 2^(-|J|)`.
  have hcoeff_le (S : Finset ↥J) : |fourierCoeff ψ S| ≤ (2 : ℝ) ^ (-(J.card : ℤ)) := by
    rw [fourierCoeff_eq_sum, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ↥J)]
    have hcard : Fintype.card ↥J = J.card := Fintype.card_coe J
    rw [hcard, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
    conv_rhs => rw [← one_mul ((2 : ℝ) ^ J.card)⁻¹]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc |∑ z : J → Bool, ψ z * chi ℝ S z|
        ≤ ∑ z : J → Bool, |ψ z * chi ℝ S z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : J → Bool, |ψ z| := Finset.sum_congr rfl fun z _ => by
          rw [abs_mul, BitString.abs_chi, mul_one]
      _ = 1 := hψ1
  -- Step 3: Expand `R^2 * tr((Ψ Ψᵀ)²)` and bound each term using `bound_each_trace`.
  have htr_bound :
      R ^ 2 * Matrix.trace ((Ψ * Ψᵀ) * (Ψ * Ψᵀ)) ≤
        (∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ)))) ^ 4 := by
    let c : ℝ := (2 : ℝ) ^ J.card / R
    let A : Matrix ↥U ↥V ℝ := ∑ S ∈ highS, fourierCoeff ψ S • matS S
    have hscale_tr : Matrix.trace ((Ψ * Ψᵀ) * (Ψ * Ψᵀ)) =
        c ^ 4 * Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) := by
      rw [hΨ_exp]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have hexp_A : Matrix.trace ((A * Aᵀ) * (A * Aᵀ)) =
        ∑ S₁ ∈ highS, ∑ T₁ ∈ highS, ∑ S₂ ∈ highS, ∑ T₂ ∈ highS,
          (fourierCoeff ψ S₁ * fourierCoeff ψ T₁ * fourierCoeff ψ S₂ * fourierCoeff ψ T₂) *
            Matrix.trace (matS S₁ * (matS T₁)ᵀ * matS S₂ * (matS T₂)ᵀ) := by
      have hAA : A * Aᵀ = ∑ S₁ ∈ highS, ∑ T₁ ∈ highS,
          (fourierCoeff ψ S₁ * fourierCoeff ψ T₁) • (matS S₁ * (matS T₁)ᵀ) := by
        dsimp only [A]
        rw [Matrix.transpose_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hAA, Matrix.sum_mul]
      simp only [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Matrix.sum_mul]
      simp only [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Matrix.mul_sum]
      simp only [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      rw [Matrix.mul_sum]
      simp only [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Matrix.mul_assoc]
      ring
    rw [hscale_tr, hexp_A]
    have hc4 : R ^ 2 * c ^ 4 = ((2 : ℝ) ^ J.card) ^ 4 / R ^ 2 := by
      dsimp only [c]; field_simp [hRpos.ne']
    rw [← mul_assoc, hc4, Finset.mul_sum]
    have h4pow :
        (∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ)))) ^ 4 =
        ∑ S₁ ∈ highS, ∑ T₁ ∈ highS, ∑ S₂ ∈ highS, ∑ T₂ ∈ highS,
          (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) *
            ((S₁.card : ℝ) + (T₁.card : ℝ) + (S₂.card : ℝ) + (T₂.card : ℝ)))) := by
      have hpow4_eq (x : ℝ) : x ^ 4 = x * x * x * x := by ring
      rw [hpow4_eq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun T₁ _ =>
        Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun T₂ _ => ?_
      simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h4pow]
    refine Finset.sum_le_sum fun S₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T₂ _ => ?_
    have hprod_coeff :
        |fourierCoeff ψ S₁ * fourierCoeff ψ T₁ * fourierCoeff ψ S₂ * fourierCoeff ψ T₂| ≤
          (((2 : ℝ) ^ J.card) ^ 4)⁻¹ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |fourierCoeff ψ S₁| * |fourierCoeff ψ T₁| * |fourierCoeff ψ S₂| * |fourierCoeff ψ T₂|
          ≤ (2 : ℝ) ^ (-(J.card : ℤ)) * (2 : ℝ) ^ (-(J.card : ℤ)) *
              (2 : ℝ) ^ (-(J.card : ℤ)) * (2 : ℝ) ^ (-(J.card : ℤ)) := by
            gcongr <;> exact hcoeff_le _
        _ = (((2 : ℝ) ^ J.card) ^ 4)⁻¹ := by
            rw [_root_.zpow_neg, zpow_natCast]; field_simp
    have htr_term := bound_each_trace
      (Finset.image_subset_iff.mpr fun i _ => i.2 : S₁.image Subtype.val ⊆ J)
      (Finset.image_subset_iff.mpr fun i _ => i.2 : T₁.image Subtype.val ⊆ J)
      (Finset.image_subset_iff.mpr fun i _ => i.2 : S₂.image Subtype.val ⊆ J)
      (Finset.image_subset_iff.mpr fun i _ => i.2 : T₂.image Subtype.val ⊆ J)
      U V hU hV hμX hμY
    have hcards : (S₁.image Subtype.val).card = S₁.card ∧
        (T₁.image Subtype.val).card = T₁.card ∧
        (S₂.image Subtype.val).card = S₂.card ∧
        (T₂.image Subtype.val).card = T₂.card :=
      ⟨Finset.card_image_of_injective _ Subtype.val_injective,
       Finset.card_image_of_injective _ Subtype.val_injective,
       Finset.card_image_of_injective _ Subtype.val_injective,
       Finset.card_image_of_injective _ Subtype.val_injective⟩
    rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2] at htr_term
    calc ((2 : ℝ) ^ J.card) ^ 4 / R ^ 2 *
          (fourierCoeff ψ S₁ * fourierCoeff ψ T₁ * fourierCoeff ψ S₂ * fourierCoeff ψ T₂ *
            Matrix.trace (matS S₁ * (matS T₁)ᵀ * matS S₂ * (matS T₂)ᵀ))
        ≤ ((2 : ℝ) ^ J.card) ^ 4 / R ^ 2 *
          (|fourierCoeff ψ S₁ * fourierCoeff ψ T₁ * fourierCoeff ψ S₂ * fourierCoeff ψ T₂| *
            |Matrix.trace (matS S₁ * (matS T₁)ᵀ * matS S₂ * (matS T₂)ᵀ)|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((2 : ℝ) ^ J.card) ^ 4 / R ^ 2 *
          ((((2 : ℝ) ^ J.card) ^ 4)⁻¹ *
            |Matrix.trace (matS S₁ * (matS T₁)ᵀ * matS S₂ * (matS T₂)ᵀ)|) := by
          gcongr
      _ = |Matrix.trace (matS S₁ * (matS T₁)ᵀ * matS S₂ * (matS T₂)ᵀ)| / R ^ 2 := by
          field_simp [hRpos.ne']
      _ ≤ _ := htr_term
  -- Step 4: Take 4th root to get `‖Ψ‖ √R ≤ ∑_{|S| ≥ d} 2^(-0.11 b |S|)`.
  have hnorm_le_sum : ‖Ψ‖ * √R ≤
      ∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ))) := by
    have h4 : (‖Ψ‖ * √R) ^ 4 ≤
        (∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ)))) ^ 4 := by
      calc (‖Ψ‖ * √R) ^ 4 = R ^ 2 * ‖Ψ‖ ^ 4 := by
            rw [mul_pow, show (√R) ^ 4 = ((√R) ^ 2) ^ 2 by ring, Real.sq_sqrt hRpos.le]; ring
        _ ≤ R ^ 2 * Matrix.trace ((Ψ * Ψᵀ) * (Ψ * Ψᵀ)) :=
            mul_le_mul_of_nonneg_left (l2OpNorm_pow_four_le_trace_sq Ψ) (by positivity)
        _ ≤ _ := htr_bound
    have hsum_nn : 0 ≤ ∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ))) :=
      Finset.sum_nonneg fun _ _ => by positivity
    by_contra hlt
    push Not at hlt
    have hstrict : (∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ)))) ^ 4 <
        (‖Ψ‖ * √R) ^ 4 := pow_lt_pow_left₀ hlt hsum_nn (by norm_num)
    linarith
  -- Step 5: Bound `∑_{|S| ≥ d} 2^(-0.11 b |S|) ≤ 2^(-0.055 b d)` for `d ≥ 1`, `n ≥ 16`.
  refine hnorm_le_sum.trans ?_
  set r : ℝ := (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb80 : (80 : ℝ) ≤ (b : ℝ) := by
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    linarith
  -- Group subsets `S ∈ highS` by cardinality `k ∈ [d, |J|]`.
  have hgroup :
      (∑ S ∈ highS, (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ)))) =
      ∑ k ∈ Finset.Icc d J.card, ((J.card.choose k : ℕ) : ℝ) * r ^ k := by
    have hrew (S : Finset ↥J) :
        (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ) * (S.card : ℝ))) = r ^ S.card := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    simp_rw [hrew]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc d J.card)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hdk : d ≤ k := (Finset.mem_Icc.mp hk).1
      have hcard_k : (highS.filter fun S => S.card = k).card = J.card.choose k := by
        have hfeq : highS.filter (fun S : Finset ↥J => S.card = k) =
            (Finset.univ : Finset ↥J).powersetCard k := by
          ext S
          simp only [highS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by omega, h⟩
        rw [hfeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
      calc ∑ S ∈ highS.filter (fun S => S.card = k), r ^ S.card
          = ∑ _S ∈ highS.filter (fun S => S.card = k), r ^ k :=
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
        _ = ((J.card.choose k : ℕ) : ℝ) * r ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_k]
    · intro S hS
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, ?_⟩
      exact (Finset.card_le_univ S).trans_eq (Fintype.card_coe J)
  rw [hgroup]
  -- Use `C(|J|, k) ≤ n^k` and sum the geometric series `∑_{k=d}^|J| (n r)^k`.
  have hnr_le : (n : ℝ) * r ≤ (2 : ℝ) ^ (-((6 / 100 : ℝ) * (b : ℝ))) := by
    have hn_rpow : (n : ℝ) ≤ (2 : ℝ) ^ ((5 / 100 : ℝ) * (b : ℝ)) := by
      have hlog : Real.logb 2 (n : ℝ) ≤ (5 / 100 : ℝ) * (b : ℝ) := by linarith
      calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        _ ≤ (2 : ℝ) ^ ((5 / 100 : ℝ) * (b : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    calc (n : ℝ) * r ≤ (2 : ℝ) ^ ((5 / 100 : ℝ) * (b : ℝ)) *
            (2 : ℝ) ^ (-((11 / 100 : ℝ) * (b : ℝ))) := mul_le_mul_of_nonneg_right hn_rpow hr_pos.le
      _ = (2 : ℝ) ^ (-((6 / 100 : ℝ) * (b : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  set q : ℝ := (2 : ℝ) ^ (-((6 / 100 : ℝ) * (b : ℝ)))
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ (1 / 16 : ℝ) := by
    have hexp : -((6 / 100 : ℝ) * (b : ℝ)) ≤ -4 := by linarith
    calc q ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 16 := by norm_num
  have h1q : (15 / 16 : ℝ) ≤ 1 - q := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hchoose_le (k : ℕ) : ((J.card.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
    have hJn : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
    have hnat : J.card.choose k ≤ n ^ k := by
      calc J.card.choose k ≤ J.card ^ k := Nat.choose_le_pow J.card k
        _ ≤ n ^ k := Nat.pow_le_pow_left hJn k
    exact_mod_cast hnat
  have hgeom : ∑ k ∈ Finset.Icc d J.card, q ^ k ≤ q ^ d / (1 - q) := by
    by_cases hdJ : d ≤ J.card
    · let emb : ℕ ↪ ℕ := ⟨fun i => d + i, fun _ _ h => Nat.add_left_cancel h⟩
      have hemb (i : ℕ) : emb i = d + i := rfl
      have hIcc : Finset.Icc d J.card = (Finset.range (J.card - d + 1)).map emb := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - d, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hIcc, Finset.sum_map]
      simp only [hemb, pow_add, ← Finset.mul_sum]
      rw [geom_sum_eq (by linarith : q ≠ 1)]
      have hneg : 1 - q ^ (J.card - d + 1) ≤ 1 := by
        have : 0 ≤ q ^ (J.card - d + 1) := by positivity
        linarith
      have hdiv : (q ^ (J.card - d + 1) - 1) / (q - 1) = (1 - q ^ (J.card - d + 1)) / (1 - q) := by
        field_simp [h1q_pos.ne', (show q - 1 ≠ 0 by linarith)]
        ring
      rw [hdiv, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq_pos.le d]) h1q_pos.le
    · have hemp : Finset.Icc d J.card = ∅ := Finset.Icc_eq_empty hdJ
      rw [hemp, Finset.sum_empty]
      positivity
  calc ∑ k ∈ Finset.Icc d J.card, ((J.card.choose k : ℕ) : ℝ) * r ^ k
      ≤ ∑ k ∈ Finset.Icc d J.card, (n : ℝ) ^ k * r ^ k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hchoose_le k) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc d J.card, q ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hnr_le k
    _ ≤ q ^ d / (1 - q) := hgeom
    _ ≤ (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by
        rw [div_le_iff₀ h1q_pos]
        have hqd : q ^ d = (2 : ℝ) ^ (-((6 / 100 : ℝ) * (b : ℝ) * (d : ℝ))) := by
          dsimp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hqd]
        have hsplit : (2 : ℝ) ^ (-((6 / 100 : ℝ) * (b : ℝ) * (d : ℝ))) =
            (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) *
              (2 : ℝ) ^ (-((5 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hexp : -((5 / 1000 : ℝ) * (b : ℝ) * (d : ℝ)) ≤ -(2 / 5 : ℝ) := by nlinarith
        have h24 : (2 : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 15 / 16 := by
          have hpow5 : ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ 5 ≤ (15 / 16 : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 15 / 16) (by norm_num : 5 ≠ 0)
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (h24.trans h1q)

/-- **Lemma 3.3 (`lem:bound_spectral_norm`)**: Under the hypotheses of `bound_spectral_norm_exp`,
`‖Ψ‖ · √|R| ≤ n^(-1.1 d)`. -/
theorem bound_spectral_norm {n b d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hn : 16 ≤ n) (hd : 1 ≤ d)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (J : Finset (Fin n))
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hμX : ((FinDist.uniformOfFinset U hU).map Prod.fst).IsDense (99 / 100 : ℝ))
    (hμY : ((FinDist.uniformOfFinset V hV).map Prod.fst).IsDense (99 / 100 : ℝ))
    {ψ : (J → Bool) → ℝ} (hψ1 : l1Norm ψ = 1)
    (hψorth : ∀ S : Finset ↥J, S.card < d → fourierCoeff ψ S = 0) :
    ‖liftedWitnessMatrix U V ψ‖ * √((U.card : ℝ) * (V.card : ℝ)) ≤
      (n : ℝ) ^ (-((11 / 10 : ℝ) * (d : ℝ))) := by
  refine (bound_spectral_norm_exp hn hd hb J U V hU hV hμX hμY hψ1 hψorth).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_eq : (n : ℝ) ^ (-((11 / 10 : ℝ) * (d : ℝ))) =
      (2 : ℝ) ^ (-((11 / 10 : ℝ) * Real.logb 2 (n : ℝ) * (d : ℝ))) := by
    rw [show -((11 / 10 : ℝ) * Real.logb 2 (n : ℝ) * (d : ℝ)) =
        Real.logb 2 (n : ℝ) * (-((11 / 10 : ℝ) * (d : ℝ))) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  rw [hn_eq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- **Boundary counterexample for Lemma 3.3 (`lem:bound_spectral_norm`) at `d = 0`**:
on `J = {0}` with full rectangle `U = V = Λ^J × Unit`, `ψ = δ_{0^J}` satisfies `‖ψ‖₁ = 1` and
vacuously `ψ̂_S = 0` for `|S| < 0`, yet `‖Ψ‖ · √|R| > 1 = n^0`. -/
theorem bound_spectral_norm_counterexample_deg_zero {n b : ℕ} (hn : 1 ≤ n) :
    let J : Finset (Fin n) := {⟨0, hn⟩}
    let U : Finset ((J → BitString b) × Unit) := Finset.univ
    let V : Finset ((J → BitString b) × Unit) := Finset.univ
    let ψ : (J → Bool) → ℝ := fun z => if z = (fun _ => false) then 1 else 0
    l1Norm ψ = 1 ∧
    (∀ S : Finset ↥J, S.card < 0 → fourierCoeff ψ S = 0) ∧
    (n : ℝ) ^ (-((11 / 10 : ℝ) * (0 : ℕ))) <
      ‖liftedWitnessMatrix U V ψ‖ * √((U.card : ℝ) * (V.card : ℝ)) := by
  intro J U V ψ
  have hl1 : l1Norm ψ = 1 := by
    rw [l1Norm_eq_sum, Finset.sum_eq_single (fun _ => false)]
    · simp [ψ]
    · intro x _ hx; simp [ψ, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hl1, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
  -- Direct bound via `Matrix.abs_sum_sum_le_l2_opNorm`:
  -- `∑_{u,v} Ψ_{u,v} ≤ ‖Ψ‖ · √(|U| · |V|)`.
  have hcard : U.card = 2 ^ b ∧ V.card = 2 ^ b := by
    constructor <;> simp [U, V, J, Fintype.card_bool, Fintype.card_fin]
  have hsum_le : ∑ u : U, ∑ v : V, liftedWitnessMatrix U V ψ u v ≤
      ‖liftedWitnessMatrix U V ψ‖ * √((U.card : ℝ) * (V.card : ℝ)) := by
    have h := Matrix.abs_sum_sum_le_l2_opNorm (liftedWitnessMatrix U V ψ) Finset.univ Finset.univ
    simp only [Finset.card_univ, Fintype.card_coe] at h
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
    exact (le_abs_self _).trans h
  -- Compute `∑_{u,v} Ψ_{u,v} = 1 + 2^(-b) > 1`!
  have hsum_val : ∑ u : U, ∑ v : V, liftedWitnessMatrix U V ψ u v = 1 + ((2 : ℝ) ^ b)⁻¹ := by
    have hJ1 : J.card = 1 := Finset.card_singleton _
    have hrew : ∑ u : U, ∑ v : V, liftedWitnessMatrix U V ψ u v =
        (2 : ℝ) / ((2 : ℝ) ^ b * (2 : ℝ) ^ b) *
          ∑ x : BitString b, ∑ y : BitString b,
            if ipGadget x y = false then (1 : ℝ) else 0 := by
      simp only [liftedWitnessMatrix, Matrix.of_apply, hJ1, pow_one, hcard.1, hcard.2,
        Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
      congr 1
      let eqv : ↥U ≃ BitString b :=
        { toFun := fun u => u.1.1 ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩
          invFun := fun x => ⟨(fun _ => x, ()), Finset.mem_univ _⟩
          left_inv := fun ⟨⟨f, u⟩, _⟩ => by
            apply Subtype.ext; apply Prod.ext
            · funext ⟨i, hi⟩
              obtain rfl : i = ⟨0, hn⟩ := Finset.mem_singleton.mp hi; rfl
            · exact Subsingleton.elim _ _
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eqv _ _ fun u => Fintype.sum_equiv eqv _ _ fun v => ?_
      dsimp only [ψ]
      have hiff : ipGadgetOn J u.1.1 v.1.1 = (fun _ => false) ↔
          ipGadget (eqv u) (eqv v) = false := by
        constructor
        · intro h; exact congrFun h ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩
        · intro h; funext ⟨i, hi⟩
          obtain rfl : i = ⟨0, hn⟩ := Finset.mem_singleton.mp hi; exact h
      simp [hiff]
    rw [hrew]
    have hcnt : ∑ x : BitString b, ∑ y : BitString b,
          (if ipGadget x y = false then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ b * (2 : ℝ) ^ b + (2 : ℝ) ^ b) / 2 := by
      have hterm (x y : BitString b) :
          (if ipGadget x y = false then (1 : ℝ) else 0) = (1 + signVal (ipGadget x y)) / 2 := by
        cases ipGadget x y <;> norm_num
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sum_signVal_ipGadget]
      simp [Finset.sum_ite_eq']
    rw [hcnt]
    field_simp
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ b)⁻¹ := by positivity
  linarith

/-! ### Theorem 3.1: Lifting on dense rectangles (`thm:lifting_on_rectangle`) -/

/-- **Theorem 3.1 (`thm:lifting_on_rectangle`)**: Let `n ≥ 32`, `b ≥ 20 log₂ n`, `J ⊆ [n]`,
and let `U ⊆ Λ^J × α`, `V ⊆ Λ^J × β` be nonempty sets whose `Λ^J`-marginals `X, Y` (under the
uniform distributions on `U, V`) are both `0.99`-dense. For any `{±1}`-valued Boolean function
`f : {0, 1}^J → {±1}`, letting `F(u, v) = f(G^J(u.1, v.1))` on `U × V`, we have
`(1 / 200) · deg_{1/3}(f) · b ≤ Q^*_{0.1}(F)`. -/
theorem lifting_on_rectangle {n b : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hn : 32 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (J : Finset (Fin n))
    (U : Finset ((J → BitString b) × α)) (V : Finset ((J → BitString b) × β))
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hμX : ((FinDist.uniformOfFinset U hU).map Prod.fst).IsDense (99 / 100 : ℝ))
    (hμY : ((FinDist.uniformOfFinset V hV).map Prod.fst).IsDense (99 / 100 : ℝ))
    {f : (J → Bool) → ℝ} (hf : IsSignValued f) :
    (1 / 200 : ℝ) * (realApproxDegree (1 / 3 : ℝ) f : ℝ) * (b : ℝ) ≤
      (QuantumProtocol.entangledQCC
        (fun (u : U) (v : V) => f (ipGadgetOn J u.1.1 v.1.1)) (1 / 10 : ℝ) : ℝ) := by
  set d := realApproxDegree (1 / 3 : ℝ) f
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0]
  obtain ⟨ψ, hψ1, hψip, hψorth⟩ := dual_polynomial_of_signValued hf (by norm_num) (by norm_num)
    (le_refl d)
  obtain ⟨h1norm, hip⟩ := bound_one_norm_and_ip (by omega : 18 ≤ n) hb J U V hU hV hμX hμY
    hf hψ1 hψip
  have hspec := bound_spectral_norm_exp (by omega : 16 ≤ n) hdpos hb J U V hU hV hμX hμY
    hψ1 hψorth
  let F : ↥U → ↥V → ℝ := fun u v => f (ipGadgetOn J u.1.1 v.1.1)
  have hF : ∀ u v, F u v = 1 ∨ F u v = -1 := fun u v => hf _
  obtain ⟨P, hP⟩ := QuantumProtocol.exists_quantumProtocol_eq_entangledQCC
    (F := F) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  set t := QuantumProtocol.entangledQCC F (1 / 10 : ℝ)
  have hdisc := QuantumProtocol.discrepancy_bound_mul hF (liftedWitnessMatrix U V ψ) hP
  simp only [Fintype.card_coe] at hdisc
  have hnum : (128 / 1000 : ℝ) ≤
      innerProd (Function.uncurry F) (Function.uncurry (liftedWitnessMatrix U V ψ)) -
        2 * (1 / 10 : ℝ) * l1Norm (Function.uncurry (liftedWitnessMatrix U V ψ)) := by
    linarith
  have hupper : (128 / 1000 : ℝ) ≤
      3 * (2 : ℝ) ^ t * (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by
    calc (128 / 1000 : ℝ)
        ≤ 3 * (2 : ℝ) ^ t * ‖liftedWitnessMatrix U V ψ‖ *
            √((U.card : ℝ) * (V.card : ℝ)) := hnum.trans hdisc
      _ = 3 * (2 : ℝ) ^ t * (‖liftedWitnessMatrix U V ψ‖ *
            √((U.card : ℝ) * (V.card : ℝ))) := by ring
      _ ≤ 3 * (2 : ℝ) ^ t * (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
  have hexp_ineq : (2 : ℝ) ^ ((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ) - 5) ≤ (2 : ℝ) ^ (t : ℝ) := by
    have h25 : (3 : ℝ) / (128 / 1000 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by positivity
    have hmul : (2 : ℝ) ^ (-5 : ℝ) ≤
        (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ))) := by
      rw [Real.rpow_natCast]
      have : (1 / 32 : ℝ) = (2 : ℝ) ^ (-5 : ℝ) := by norm_num
      linarith
    have hinv := mul_le_mul_of_nonneg_right hmul
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ)))
    rw [mul_assoc ((2 : ℝ) ^ (t : ℝ)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one] at hinv
    have heq : (-5 : ℝ) + (55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ) =
        (55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ) - 5 := by ring
    rwa [heq] at hinv
  have ht_ge : (55 / 1000 : ℝ) * (b : ℝ) * (d : ℝ) - 5 ≤ (t : ℝ) := by
    by_contra hlt; push Not at hlt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb100 : (100 : ℝ) ≤ (b : ℝ) := by
    have hlog5 : (5 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
      linarith
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
  nlinarith

end Papers.arxiv_2511_17227
