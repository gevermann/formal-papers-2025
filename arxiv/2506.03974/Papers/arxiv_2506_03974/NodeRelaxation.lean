module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2506_03974.NodeDefs

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex and Dual Node Relaxations, Weak Duality, and Pruning

Convex biconjugate characterizations of coordinate-wise node penalties, regularity, convexity,
coercivity, and minimizer attainment for the convexified node relaxation $\tilde{F}^\nu$,
Fenchel–Rockafellar dual conjugate formulas, primal-dual weak duality $d^\nu \le r^\nu \le p^\nu$,
and branch-and-bound pruning validity conditions for the generic $\ell_0$-penalized framework of
Elvira, Guyard, and Herzet (`arXiv:2506.03974`).

## Main declarations

- **Coordinate-wise biconjugate relaxation**: `biconjugate_nodeRegFun_of_mem_left`,
  `biconjugate_nodeRegFun_of_mem_right`, `biconjugate_nodeRegFun_of_mem_right_of_disjoint`,
  `biconjugate_nodeRegFun_of_notMem`, `biconjugate_nodeRegFun_eq`.
- **Convexity, regularity, attainment, and lower-bound validity of $\tilde{F}^\nu$**:
  `nodeRelaxObjFun_isProperPotential`, `lowerSemicontinuous_nodeRelaxObjFun`,
  `convex_epigraph_nodeRelaxObjFun`, `isCoercive_nodeRelaxObjFun`,
  `exists_isMinOn_nodeRelaxObjFun`, `nodeRelaxInf_eq_min`, `nodeRelaxInf_le_nodeInf`.
- **Fenchel–Rockafellar dual conjugate and weak duality**:
  `fenchelConjugate_nodeRelaxRegFun_of_mem_left`,
  `fenchelConjugate_nodeRelaxRegFun_of_mem_right`,
  `fenchelConjugate_nodeRelaxRegFun_of_notMem`, `fenchelConjugate_nodeRelaxRegFun_eq`,
  `nodeDualObj_le_nodeRelaxObjFun`, `nodeDualSup_le_nodeRelaxInf`, `nodeDualSup_le_nodeInf`.
- **Pruning validity conditions**: `lt_obj_of_mem_nodeRegion_of_lt_nodeInf`,
  `pruning_of_lt_nodeInf`, `pruning_of_relaxed_bound`, `pruning_of_lt_nodeRelaxInf`,
  `pruning_of_lt_nodeDualObj`.

## Source correspondence

- `sections/bnb.tex`:
  `\label{sec:bnb:pruning-bounding}`, `\label{eq:conj-relaxregfunc}`.
- `sections/proofs-existence.tex`:
  `\label{proof:existence-minimizer-relax-node}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2506_03974

/-! ### Private algebraic, topological, and variational helpers -/

section PrivateHelpers

private lemma innerₗ_flip_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E :=
  LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ real_inner_comm a b

private lemma indicator_zero_eq_charIndicator :
    (fun x : ℝ ↦ if x = 0 then (0 : EReal) else ⊤) =
      VariationalAnalysis.charIndicator ({0} : Set ℝ) := by
  ext x
  by_cases hx : x = 0
  · simp [hx, VariationalAnalysis.charIndicator_of_mem]
  · simp [hx, VariationalAnalysis.charIndicator_of_notMem]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : (∑ i ∈ s, φ i) ≠ ⊥ :=
  Finset.sum_induction φ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) hφ

private lemma sum_ereal_nonneg {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) : 0 ≤ ∑ i ∈ s, φ i :=
  Finset.sum_induction φ (0 ≤ ·) (fun _ _ ha hb ↦ add_nonneg ha hb) le_rfl hφ

private lemma single_le_sum_ereal {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    φ i₀ ≤ ∑ i ∈ s, φ i := by
  classical
  rw [← Finset.add_sum_erase s φ hi₀]
  exact le_add_of_nonneg_right
    (sum_ereal_nonneg (s.erase i₀) φ fun i hi ↦ hφ i (Finset.mem_of_mem_erase hi))

private lemma sum_ereal_eq_top_of_ne_bot {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hbot : ∀ i ∈ s, φ i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : φ i₀ = ⊤) :
    ∑ i ∈ s, φ i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s φ hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (sum_ereal_ne_bot (s.erase i₀) φ fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma sum_ereal_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, (g i : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma ereal_bot_sub (y : EReal) : (⊥ : EReal) - y = ⊥ := by
  induction y <;> simp

private lemma ereal_sub_top (x : EReal) : x - (⊤ : EReal) = ⊥ := by
  induction x <;> simp

private lemma eq_top_of_add_coe_eq_top {a : EReal} {r : ℝ} (h : a + (r : EReal) = ⊤) : a = ⊤ := by
  induction a <;> simp [← EReal.coe_add] at h ⊢

private lemma lsc_add_of_ne_bot {E : Type*} [TopologicalSpace E] {u v : E → EReal}
    (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v)
    (hub : ∀ x, u x ≠ ⊥) (hvb : ∀ x, v x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ u x + v x) :=
  hu.add' hv fun x ↦ EReal.continuousAt_add (.inr (hvb x)) (.inl (hub x))

private lemma lsc_sum_of_ne_bot {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (φ : ι → E → EReal) (hlsc : ∀ i ∈ s, LowerSemicontinuous (φ i))
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuous_const (y := (0 : EReal))).lowerSemicontinuous
  | @insert a s ha ih =>
    have hs_lsc := ih (fun i hi ↦ hlsc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    have hs_bot : ∀ x, (∑ i ∈ s, φ i x) ≠ ⊥ := fun x ↦ sum_ereal_ne_bot s (fun i ↦ φ i x)
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x)
    simp only [Finset.sum_insert ha]
    exact lsc_add_of_ne_bot (hlsc a (Finset.mem_insert_self a s)) hs_lsc
      (hbot a (Finset.mem_insert_self a s)) hs_bot

private lemma isCoercive_of_le {E : Type*} [Norm E] {u v : E → EReal}
    (hu : VariationalAnalysis.IsCoercive u) (huv : ∀ x, u x ≤ v x) :
    VariationalAnalysis.IsCoercive v := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hu ⊢
  intro M
  obtain ⟨R, hR⟩ := hu M
  exact ⟨R, fun x hx ↦ (hR x hx).trans (huv x)⟩

private lemma exists_coord_le_norm_of_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Real.sqrt n * r ≤ ‖x‖) :
    ∃ i : Fin n, r ≤ ‖x i‖ := by
  by_contra hlt
  push Not at hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt : (∑ i : Fin n, ‖x i‖ ^ 2) < ∑ _i : Fin n, r ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      pow_lt_pow_left₀ (hlt i) (norm_nonneg (x i)) two_ne_zero
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hr_sq : (Real.sqrt n * r) ^ 2 = ∑ _i : Fin n, r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsq_le : (Real.sqrt n * r) ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg n) hr) hx 2
  linarith

private lemma isCoercive_add_sum_coords {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (φ : Fin n → ℝ → EReal) (hf_bdd : ∃ C : ℝ, ∀ w, (C : EReal) ≤ f w)
    (hφ_nonneg : ∀ i y, 0 ≤ φ i y)
    (hφ_coer : ∀ i, VariationalAnalysis.IsCoercive (φ i)) :
    VariationalAnalysis.IsCoercive
      (fun x : EuclideanSpace ℝ (Fin n) ↦ f (A x) + ∑ i : Fin n, φ i (x i)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  obtain ⟨C, hC⟩ := hf_bdd
  intro M
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    linarith
  · choose R hR using fun i : Fin n ↦
      VariationalAnalysis.isCoercive_iff_forall_exists.1 (hφ_coer i) (M - C)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set R₀ : ℝ := max 0 (Finset.univ.sup' hne R)
    refine ⟨Real.sqrt n * R₀, fun x hx ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := exists_coord_le_norm_of_le hn (le_max_left 0 _) hx
    have hRi₀ : R i₀ ≤ ‖x i₀‖ :=
      (Finset.le_sup' R (Finset.mem_univ i₀)).trans ((le_max_right 0 _).trans hi₀)
    have hφ_le : ((M - C : ℝ) : EReal) ≤ ∑ i : Fin n, φ i (x i) :=
      (hR i₀ (x i₀) hRi₀).trans (single_le_sum_ereal Finset.univ (fun i ↦ φ i (x i))
        (fun i _ ↦ hφ_nonneg i (x i)) (Finset.mem_univ i₀))
    have hM_eq : (M : EReal) = (C : EReal) + ((M - C : ℝ) : EReal) := by
      rw [← EReal.coe_add, add_sub_cancel]
    rw [hM_eq]
    exact add_le_add (hC (A x)) hφ_le

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [SMul ℝ E] {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ (p.2 : EReal)})
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ (p.2 : EReal)})
    (hub : ∀ x, u x ≠ ⊥) (hvb : ∀ x, v x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | u p.1 + v p.1 ≤ (p.2 : EReal)} := by
  have hfin : ∀ {x : E} {r : ℝ}, u x + v x ≤ (r : EReal) →
      u x ≠ ⊤ ∧ v x ≠ ⊤ ∧ (u x).toReal + (v x).toReal ≤ r := fun {x r} hxr ↦ by
    have hut : u x ≠ ⊤ := fun ht ↦ EReal.coe_ne_top r (top_le_iff.1
      (EReal.top_add_of_ne_bot (hvb x) ▸ ht ▸ hxr))
    have hvt : v x ≠ ⊤ := fun ht ↦ EReal.coe_ne_top r (top_le_iff.1
      (EReal.add_top_of_ne_bot (hub x) ▸ ht ▸ hxr))
    refine ⟨hut, hvt, EReal.coe_le_coe_iff.1 ?_⟩
    rwa [EReal.coe_add, EReal.coe_toReal hut (hub x), EReal.coe_toReal hvt (hvb x)]
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  obtain ⟨hu₁, hv₁, hle₁⟩ := hfin hx₁
  obtain ⟨hu₂, hv₂, hle₂⟩ := hfin hx₂
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hu hu₁ hu₂ ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hv hv₁ hv₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

private lemma convex_epigraph_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] (s : Finset ι)
    (φ : ι → E → EReal)
    (hconv : ∀ i ∈ s, Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ s, φ i p.1) ≤ (p.2 : EReal)} := by
  classical
  induction s using Finset.induction with
  | empty =>
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
    simp only [Finset.sum_empty, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_nonneg] at hx₁ hx₂ ⊢
    nlinarith
  | @insert a s ha ih =>
    have hs_conv := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    have hs_bot : ∀ x, (∑ i ∈ s, φ i x) ≠ ⊥ := fun x ↦ sum_ereal_ne_bot s (fun i ↦ φ i x)
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x)
    simp only [Finset.sum_insert ha]
    exact convex_epigraph_add (hconv a (Finset.mem_insert_self a s)) hs_conv
      (hbot a (Finset.mem_insert_self a s)) hs_bot

private lemma convex_epigraph_add_const {φ : ℝ → EReal}
    (hφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) (lam : ℝ) :
    Convex ℝ {p : ℝ × ℝ | φ p.1 + (lam : EReal) ≤ (p.2 : EReal)} := by
  have hiff : ∀ x r : ℝ, φ x ≤ ((r - lam : ℝ) : EReal) ↔ φ x + (lam : EReal) ≤ (r : EReal) :=
    fun x r ↦ by rw [EReal.coe_sub,
      EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hcomb := hφ (x := (x₁, r₁ - lam)) (y := (x₂, r₂ - lam))
    ((hiff x₁ r₁).2 hx₁) ((hiff x₂ r₂).2 hx₂) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hr_eq : a * r₁ + b * r₂ = (a * (r₁ - lam) + b * (r₂ - lam)) + lam := by
    linear_combination lam * hab
  rw [hr_eq, EReal.coe_add]
  exact add_le_add hcomb le_rfl

private lemma convex_epigraph_comp_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → EReal}
    (hf : Convex ℝ {p : F × ℝ | f p.1 ≤ (p.2 : EReal)}) (L : E →ₗ[ℝ] F) :
    Convex ℝ {p : E × ℝ | f (L p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  rw [map_add, map_smul, map_smul]
  have hmem := hf (x := (L x₁, r₁)) (y := (L x₂, r₂)) hx₁ hx₂ ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmem

private lemma ereal_eq_top_of_coe_sub_bot_le {r : ℝ} {b a' : EReal} (hb : b = ⊥)
    (h : (r : EReal) - b ≤ a') : a' = ⊤ := by
  rw [hb, EReal.coe_sub_bot, top_le_iff] at h
  exact h

private lemma ereal_ne_bot_of_coe_sub_le {r : ℝ} {a a' : EReal} (ha : a ≠ ⊤)
    (h : (r : EReal) - a ≤ a') : a' ≠ ⊥ := by
  induction a with
  | bot => simp [ereal_eq_top_of_coe_sub_bot_le rfl h]
  | top => exact absurd rfl ha
  | coe ra =>
    rintro rfl
    rw [← EReal.coe_sub] at h
    exact not_le_of_gt (EReal.bot_lt_coe _) h

private lemma fenchelConjugate_nodeRelaxRegFun_ne_bot_of_eq_bot {h : ℝ → EReal} {lam : ℝ} {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i₀ : Fin n} {x₀ : ℝ}
    (hbot : nodeRelaxRegFun h lam S₀ S₁ i₀ x₀ = ⊥) (j : Fin n) (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ j) w ≠ ⊥ := by
  intro hj_bot
  have hj_top : ∀ y : ℝ, nodeRelaxRegFun h lam S₀ S₁ j y = ⊤ :=
    (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ ℝ)).1 hj_bot
  have hreg_top : ∀ y : ℝ, nodeRegFun h lam S₀ S₁ j y = ⊤ := fun y ↦
    top_le_iff.1 ((hj_top y).symm.trans_le (nodeRelaxRegFun_le_nodeRegFun h lam S₀ S₁ j y))
  have hh_top : ∀ y : ℝ, h y = ⊤ := by
    by_cases hj₀ : j ∈ S₀
    · have h0 := hreg_top 0
      rw [nodeRegFun_of_mem_left_zero h lam hj₀] at h0
      exact absurd h0 (by simp)
    · by_cases hj₁ : j ∈ S₁
      · intro y
        have hy := hreg_top y
        rw [nodeRegFun_of_mem_right h lam hj₀ hj₁ y] at hy
        exact eq_top_of_add_coe_eq_top hy
      · intro y
        have hy := hreg_top y
        rw [nodeRegFun_of_notMem h lam hj₀ hj₁ y, regFun_apply] at hy
        have hl0_coe : (lam : EReal) * l0Norm y = ((if y = 0 then 0 else lam : ℝ) : EReal) := by
          by_cases hy0 : y = 0 <;> simp [hy0]
        rw [hl0_coe, add_comm] at hy
        exact eq_top_of_add_coe_eq_top hy
  by_cases hi₀ : i₀ ∈ S₀
  · rw [nodeRelaxRegFun_of_mem_left h lam hi₀ x₀] at hbot
    split_ifs at hbot <;> simp at hbot
  · by_cases hi₁ : i₀ ∈ S₁
    · rw [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ x₀, hh_top x₀,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot lam)] at hbot
      exact absurd hbot (by simp)
    · rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ x₀, biconjugate_apply] at hbot
      have hreg_eq_top : regFun h lam = (⊤ : ℝ → EReal) := by
        ext y
        rw [Pi.top_apply, regFun_apply, hh_top y]
        exact EReal.add_top_of_ne_bot (by by_cases hy0 : y = 0 <;> simp [hy0])
      have hconj_eq_bot :
          TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) = (⊥ : ℝ → EReal) := by
        ext z
        rw [hreg_eq_top, TauCeti.fenchelConjugate_top, Pi.bot_apply]
      rw [hconj_eq_bot, TauCeti.fenchelConjugate_bot] at hbot
      exact absurd hbot (by simp)

end PrivateHelpers

/-! ### Coordinate-wise biconjugate relaxation, dual conjugate, weak duality, and pruning -/

section RelaxationDualityAndPruning

/-- Biconjugate of `nodeRegFun` for an index $i \in \mathcal{S}_0$: the indicator of $\{0\}$ is
proper, lower semicontinuous, and convex, hence equal to its biconjugate. -/
theorem biconjugate_nodeRegFun_of_mem_left (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) (x : ℝ) :
    biconjugate (nodeRegFun h lam S₀ S₁ i) x = if x = 0 then 0 else ⊤ := by
  have heq : nodeRegFun h lam S₀ S₁ i = VariationalAnalysis.charIndicator ({0} : Set ℝ) := by
    rw [← indicator_zero_eq_charIndicator]
    ext y
    exact nodeRegFun_of_mem_left h lam hi y
  rw [heq, biconjugate_apply,
    congrFun VariationalAnalysis.inGamma0_charIndicator_singleton_zero.biconjugate_eq x,
    ← congrFun indicator_zero_eq_charIndicator x]

/-- Biconjugate of `nodeRegFun` for $i \in \mathcal{S}_1 \setminus \mathcal{S}_0$: under
`IsZeroMinimized`, lower semicontinuity, and convexity of $h$, $y \mapsto h(y) + \lambda$ coincides
with its biconjugate. -/
theorem biconjugate_nodeRegFun_of_mem_right {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (lam : ℝ) {n : ℕ} {S₀ S₁ : Finset (Fin n)} {i : Fin n}
    (hi₀ : i ∉ S₀) (hi₁ : i ∈ S₁) (x : ℝ) :
    biconjugate (nodeRegFun h lam S₀ S₁ i) x = h x + (lam : EReal) := by
  have heq : nodeRegFun h lam S₀ S₁ i = fun y : ℝ ↦ h y + (lam : EReal) := by
    ext y
    exact nodeRegFun_of_mem_right h lam hi₀ hi₁ y
  rw [heq, biconjugate_apply]
  exact congrFun ((hh.inGamma0 hlsc hconv).add_const lam).biconjugate_eq x

/-- Biconjugate of `nodeRegFun` for $i \in \mathcal{S}_1$ when
$\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$. -/
theorem biconjugate_nodeRegFun_of_mem_right_of_disjoint {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (lam : ℝ) {n : ℕ} {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁)
    {i : Fin n} (hi₁ : i ∈ S₁) (x : ℝ) :
    biconjugate (nodeRegFun h lam S₀ S₁ i) x = h x + (lam : EReal) :=
  biconjugate_nodeRegFun_of_mem_right hh hlsc hconv lam
    (Finset.disjoint_right.1 hdisj hi₁) hi₁ x

/-- Biconjugate of `nodeRegFun` for a free coordinate $i \notin \mathcal{S}_0 \cup \mathcal{S}_1$:
$(g_i^\nu)^{\star\star} = g^{\star\star}$. -/
theorem biconjugate_nodeRegFun_of_notMem (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∉ S₁) (x : ℝ) :
    biconjugate (nodeRegFun h lam S₀ S₁ i) x = biconjugate (regFun h lam) x := by
  rw [show nodeRegFun h lam S₀ S₁ i = regFun h lam from
    funext fun y ↦ nodeRegFun_of_notMem h lam hi₀ hi₁ y]

/-- Coordinate-wise biconjugate characterization of the relaxed node penalty: under
`IsZeroMinimized`, lower semicontinuity, and convexity of $h$, the biconjugate
$(g_i^\nu)^{\star\star}$ coincides pointwise with $\tilde{g}_i^\nu$. -/
theorem biconjugate_nodeRegFun_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (lam : ℝ) {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    biconjugate (nodeRegFun h lam S₀ S₁ i) x = nodeRelaxRegFun h lam S₀ S₁ i x := by
  by_cases hi₀ : i ∈ S₀
  · rw [biconjugate_nodeRegFun_of_mem_left h lam hi₀ x, nodeRelaxRegFun_of_mem_left h lam hi₀ x]
  · by_cases hi₁ : i ∈ S₁
    · rw [biconjugate_nodeRegFun_of_mem_right hh hlsc hconv lam hi₀ hi₁ x,
        nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ x]
    · rw [biconjugate_nodeRegFun_of_notMem h lam hi₀ hi₁ x,
        nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ x]

private lemma lowerSemicontinuous_nodeRelaxRegFun {h : ℝ → EReal}
    (hlsc : LowerSemicontinuous h) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) :
    LowerSemicontinuous (nodeRelaxRegFun h lam S₀ S₁ i) := by
  by_cases hi₀ : i ∈ S₀
  · rw [show nodeRelaxRegFun h lam S₀ S₁ i = VariationalAnalysis.charIndicator ({0} : Set ℝ) by
      rw [← indicator_zero_eq_charIndicator]; exact funext (nodeRelaxRegFun_of_mem_left h lam hi₀)]
    exact VariationalAnalysis.inGamma0_charIndicator_singleton_zero.lowerSemicontinuous
  · by_cases hi₁ : i ∈ S₁
    · rw [show nodeRelaxRegFun h lam S₀ S₁ i = fun x : ℝ ↦ h x + (lam : EReal) from
        funext (nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁)]
      exact hlsc.add' continuous_const.lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot lam)) (.inr (EReal.coe_ne_top lam))
    · rw [show nodeRelaxRegFun h lam S₀ S₁ i = TauCeti.fenchelConjugate (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) from
        funext fun x ↦ by rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ x, biconjugate_apply]]
      exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

private lemma convex_epigraph_nodeRelaxRegFun {h : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (lam : ℝ)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) :
    Convex ℝ {p : ℝ × ℝ | nodeRelaxRegFun h lam S₀ S₁ i p.1 ≤ (p.2 : EReal)} := by
  by_cases hi₀ : i ∈ S₀
  · simp only [nodeRelaxRegFun_of_mem_left h lam hi₀,
      congrFun indicator_zero_eq_charIndicator]
    exact VariationalAnalysis.inGamma0_charIndicator_singleton_zero.convex_epigraph
  · by_cases hi₁ : i ∈ S₁
    · simp only [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁]
      exact convex_epigraph_add_const hconv lam
    · simp only [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁, biconjugate_apply]
      exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _

private lemma isCoercive_nodeRelaxRegFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) :
    VariationalAnalysis.IsCoercive (nodeRelaxRegFun h lam S₀ S₁ i) := by
  by_cases hi₀ : i ∈ S₀
  · rw [show nodeRelaxRegFun h lam S₀ S₁ i = VariationalAnalysis.charIndicator ({0} : Set ℝ) by
      rw [← indicator_zero_eq_charIndicator]; exact funext (nodeRelaxRegFun_of_mem_left h lam hi₀)]
    exact VariationalAnalysis.isCoercive_charIndicator_singleton_zero
  · by_cases hi₁ : i ∈ S₁
    · refine isCoercive_of_le hcoer fun x ↦ ?_
      rw [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ x]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.2 hlam)
    · refine isCoercive_of_le hcoer fun x ↦ ?_
      rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ x, biconjugate_apply,
        ← congrFun (hh.inGamma0 hlsc hconv).biconjugate_eq x]
      exact TauCeti.fenchelConjugate_antitone (innerₗ ℝ)
        (TauCeti.fenchelConjugate_antitone (innerₗ ℝ) (le_regFun hlam)) x

/-- Under `DataFitAssumptions f`, `IsZeroMinimized h`, and $\lambda \ge 0$, the relaxed node
objective $\tilde{F}^\nu$ is a proper potential on $\mathbb{R}^n$. -/
theorem nodeRelaxObjFun_isProperPotential {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) (S₀ S₁ : Finset (Fin n)) :
    VariationalAnalysis.IsProperPotential (nodeRelaxObjFun f A h lam S₀ S₁) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · rw [nodeRelaxObjFun_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hf.ne_bot (A x),
      sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i))
        fun i _ ↦ nodeRelaxRegFun_ne_bot hh hlam S₀ S₁ i (x i)⟩
  · rw [nodeRelaxObjFun_apply, map_zero]
    refine EReal.add_ne_top hf.zero_ne_top ?_
    refine Finset.sum_induction (fun i : Fin n ↦ nodeRelaxRegFun h lam S₀ S₁ i 0) (· ≠ ⊤)
      (fun _ _ ha hb ↦ EReal.add_ne_top ha hb) (by simp) fun i _ ↦ ?_
    by_cases hi₀ : i ∈ S₀
    · simp [hi₀]
    · by_cases hi₁ : i ∈ S₁
      · rw [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ 0, hh.apply_zero, zero_add]
        exact EReal.coe_ne_top lam
      · rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ 0, biconjugate_regFun_zero hh hlam]
        exact EReal.coe_ne_top 0

/-- Under `DataFitAssumptions f`, `IsZeroMinimized h`, lower semicontinuity of $h$, and
$\lambda \ge 0$, the relaxed node objective $\tilde{F}^\nu$ is lower semicontinuous on
$\mathbb{R}^n$. -/
theorem lowerSemicontinuous_nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) {lam : ℝ} (hlam : 0 ≤ lam) (S₀ S₁ : Finset (Fin n)) :
    LowerSemicontinuous (nodeRelaxObjFun f A h lam S₀ S₁) := by
  rw [nodeRelaxObjFun_eq]
  have hfA : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (A x)) :=
    hf.lowerSemicontinuous.comp A.continuous
  have hsum : LowerSemicontinuous
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (x i)) :=
    lsc_sum_of_ne_bot (E := EuclideanSpace ℝ (Fin n)) Finset.univ
      (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i))
      (fun i _ ↦ (lowerSemicontinuous_nodeRelaxRegFun hlsc lam S₀ S₁ i).comp
        (EuclideanSpace.proj i).continuous)
      (fun i _ x ↦ nodeRelaxRegFun_ne_bot hh hlam S₀ S₁ i (x i))
  exact lsc_add_of_ne_bot hfA hsum (fun x ↦ hf.ne_bot (A x)) fun x ↦
    sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i))
      fun i _ ↦ nodeRelaxRegFun_ne_bot hh hlam S₀ S₁ i (x i)

/-- Under `DataFitAssumptions f`, `IsZeroMinimized h`, convexity of $h$, and $\lambda \ge 0$, the
relaxed node objective $\tilde{F}^\nu$ has convex real epigraph on $\mathbb{R}^n$. -/
theorem convex_epigraph_nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      nodeRelaxObjFun f A h lam S₀ S₁ p.1 ≤ (p.2 : EReal)} := by
  simp only [nodeRelaxObjFun_apply]
  have hfA : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f (A p.1) ≤ (p.2 : EReal)} :=
    convex_epigraph_comp_linear hf.convex_epigraph A.toLinearMap
  have hcoord : ∀ i : Fin n, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      nodeRelaxRegFun h lam S₀ S₁ i (p.1 i) ≤ (p.2 : EReal)} := fun i ↦
    convex_epigraph_comp_linear (convex_epigraph_nodeRelaxRegFun hconv lam S₀ S₁ i)
      (EuclideanSpace.proj i).toLinearMap
  have hsum : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      (∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (p.1 i)) ≤ (p.2 : EReal)} :=
    convex_epigraph_sum (E := EuclideanSpace ℝ (Fin n)) Finset.univ
      (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i))
      (fun i _ ↦ hcoord i) (fun i _ x ↦ nodeRelaxRegFun_ne_bot hh hlam S₀ S₁ i (x i))
  exact convex_epigraph_add hfA hsum (fun x ↦ hf.ne_bot (A x)) fun x ↦
    sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i))
      fun i _ ↦ nodeRelaxRegFun_ne_bot hh hlam S₀ S₁ i (x i)

/-- Under the blanket assumptions, the relaxed node objective $\tilde{F}^\nu$ is coercive on
$\mathbb{R}^n$. -/
theorem isCoercive_nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    VariationalAnalysis.IsCoercive (nodeRelaxObjFun f A h lam S₀ S₁) := by
  rw [nodeRelaxObjFun_eq]
  exact isCoercive_add_sum_coords f A (nodeRelaxRegFun h lam S₀ S₁) hf.bddBelow
    (nodeRelaxRegFun_nonneg hh hlam S₀ S₁)
    (isCoercive_nodeRelaxRegFun hh hlsc hconv hcoer hlam S₀ S₁)

/-- Existence of a global minimizer on $\mathbb{R}^n$ for the convex node relaxation
$\tilde{F}^\nu$. -/
theorem exists_isMinOn_nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    ∃ xmin : EuclideanSpace ℝ (Fin n),
      IsMinOn (nodeRelaxObjFun f A h lam S₀ S₁) Set.univ xmin :=
  PaperLib.VariationalAnalysis.exists_isMinOn_of_isCoercive_lsc
    (nodeRelaxObjFun_isProperPotential f A hf hh hlam S₀ S₁)
    (lowerSemicontinuous_nodeRelaxObjFun f A hf hh hlsc hlam S₀ S₁)
    (isCoercive_nodeRelaxObjFun f A hf hh hlsc hconv hcoer hlam S₀ S₁)

/-- Attainment of the relaxed optimal node value $r^\nu = \min_{x \in \mathbb{R}^n}
\tilde{F}^\nu(x)$ by a global minimizer on $\mathbb{R}^n$. -/
theorem nodeRelaxInf_eq_min {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    ∃ xmin : EuclideanSpace ℝ (Fin n),
      IsMinOn (nodeRelaxObjFun f A h lam S₀ S₁) Set.univ xmin ∧
      nodeRelaxInf f A h lam S₀ S₁ = nodeRelaxObjFun f A h lam S₀ S₁ xmin := by
  obtain ⟨xmin, hxmin⟩ :=
    exists_isMinOn_nodeRelaxObjFun f A hf hh hlsc hconv hcoer hlam S₀ S₁
  exact ⟨xmin, hxmin, le_antisymm (nodeRelaxInf_le f A h lam S₀ S₁ xmin)
    (le_nodeRelaxInf f A h lam S₀ S₁ fun x ↦ hxmin (Set.mem_univ x))⟩

/-- Lower-bound validity of the convex node relaxation: $r^\nu \le p^\nu$ for every node
$\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
theorem nodeRelaxInf_le_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeRelaxInf f A h lam S₀ S₁ ≤ nodeInf f A h lam S₀ S₁ := by
  refine le_nodeInf f A h lam S₀ S₁ fun x hx ↦ (nodeRelaxInf_le f A h lam S₀ S₁ x).trans ?_
  rw [mem_nodeRegion_iff] at hx
  rw [nodeRelaxObjFun_apply]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) (f (A x))
  by_cases hi₀ : i ∈ S₀
  · rw [nodeRelaxRegFun_of_mem_left h lam hi₀ (x i), hx.1 i hi₀]
    simp [hh.apply_zero]
  · by_cases hi₁ : i ∈ S₁
    · rw [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ (x i),
        regFun_of_ne_zero h lam (hx.2 i hi₁), add_comm]
    · rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ (x i), biconjugate_apply]
      simpa [innerₗ_flip_eq ℝ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ ℝ) (regFun h lam) (x i)

/-- Conjugate of `nodeRelaxRegFun` for an index $i \in \mathcal{S}_0$:
$(\tilde{g}_i^\nu)^\star(v) = 0$. -/
theorem fenchelConjugate_nodeRelaxRegFun_of_mem_left (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v = 0 := by
  rw [show nodeRelaxRegFun h lam S₀ S₁ i = VariationalAnalysis.charIndicator ({0} : Set ℝ) by
    rw [← indicator_zero_eq_charIndicator]; exact funext (nodeRelaxRegFun_of_mem_left h lam hi),
    VariationalAnalysis.fenchelConjugate_charIndicator_singleton_zero]

/-- Conjugate of `nodeRelaxRegFun` for an index $i \in \mathcal{S}_1$ when
$\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$:
$(\tilde{g}_i^\nu)^\star(v) = h^\star(v) - \lambda$. -/
theorem fenchelConjugate_nodeRelaxRegFun_of_mem_right (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) {i : Fin n} (hi : i ∈ S₁) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  rw [show nodeRelaxRegFun h lam S₀ S₁ i = fun x ↦ h x + (lam : EReal) from
    funext (nodeRelaxRegFun_of_mem_right_of_disjoint h lam hdisj hi)]
  exact TauCeti.fenchelConjugate_add_const (innerₗ ℝ) h lam v

/-- Conjugate of `nodeRelaxRegFun` for a free coordinate
$i \notin \mathcal{S}_0 \cup \mathcal{S}_1$: $(\tilde{g}_i^\nu)^\star(v) = g^\star(v)$. -/
theorem fenchelConjugate_nodeRelaxRegFun_of_notMem (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∉ S₁) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v := by
  rw [show nodeRelaxRegFun h lam S₀ S₁ i = biconjugate (regFun h lam) from
    funext (nodeRelaxRegFun_of_notMem h lam hi₀ hi₁), biconjugate_def]
  have htriple := TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate
    (innerₗ ℝ) (regFun h lam)
  rw [innerₗ_flip_eq ℝ] at htriple
  exact congrFun htriple v

/-- Piece-wise formula for the Fenchel conjugate $(\tilde{g}_i^\nu)^\star(v)$ of the relaxed
coordinate penalty at node $\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
theorem fenchelConjugate_nodeRelaxRegFun_eq (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) (i : Fin n) (v : ℝ) :
    (i ∈ S₀ → TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v = 0) ∧
    (i ∈ S₁ → TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) ∧
    (i ∉ S₀ ∧ i ∉ S₁ →
      TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) v =
        TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v) :=
  ⟨fun hi ↦ fenchelConjugate_nodeRelaxRegFun_of_mem_left h lam hi v,
   fun hi ↦ fenchelConjugate_nodeRelaxRegFun_of_mem_right h lam hdisj hi v,
   fun ⟨hi₀, hi₁⟩ ↦ fenchelConjugate_nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ v⟩

/-- Pointwise weak duality between the Fenchel–Rockafellar dual objective and the convex node
relaxation objective: evaluating `nodeDualObj` at any $u \in \mathbb{R}^m$ lower-bounds
`nodeRelaxObjFun` at any $x \in \mathbb{R}^n$. -/
theorem nodeDualObj_le_nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualObj f A h lam S₀ S₁ u ≤ nodeRelaxObjFun f A h lam S₀ S₁ x := by
  rw [nodeDualObj_apply, nodeRelaxObjFun_apply]
  set v : Fin n → ℝ := fun i ↦ inner ℝ (A (EuclideanSpace.single i 1)) u
  have hx_decomp : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hinner_eq : inner ℝ (A x) (-u) + ∑ i : Fin n, v i * x i = 0 := by
    have hAxu : inner ℝ (A x) u = ∑ i : Fin n, v i * x i := by
      conv_lhs => rw [hx_decomp]
      rw [map_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left, mul_comm]
    rw [inner_neg_right, hAxu, neg_add_cancel]
  set F0 : EReal := f (A x)
  set F0' : EReal := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u)
  set G : Fin n → EReal := fun i ↦ nodeRelaxRegFun h lam S₀ S₁ i (x i)
  set G' : Fin n → EReal :=
    fun i ↦ TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) (v i)
  have hfy0 : (inner ℝ (A x) (-u) : EReal) - F0 ≤ F0' := by
    simpa only [F0, F0', innerₗ_apply_apply] using
      TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (A x) (-u)
  have hfy : ∀ i : Fin n, ((v i * x i : ℝ) : EReal) - G i ≤ G' i := fun i ↦ by
    simpa [G, G', innerₗ_apply_apply] using
      TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i) (x i) (v i)
  change -F0' - ∑ i : Fin n, G' i ≤ F0 + ∑ i : Fin n, G i
  rcases eq_or_ne F0 ⊥ with hF0_bot | hF0_ne_bot
  · rw [ereal_eq_top_of_coe_sub_bot_le hF0_bot hfy0, EReal.neg_top, ereal_bot_sub]
    exact bot_le
  by_cases hG_bot : ∃ i : Fin n, G i = ⊥
  · obtain ⟨i₀, hi₀_bot⟩ := hG_bot
    rw [sum_ereal_eq_top_of_ne_bot Finset.univ G'
      (fun j _ ↦ fenchelConjugate_nodeRelaxRegFun_ne_bot_of_eq_bot hi₀_bot j (v j))
      (Finset.mem_univ i₀) (ereal_eq_top_of_coe_sub_bot_le hi₀_bot (hfy i₀)), ereal_sub_top]
    exact bot_le
  push Not at hG_bot
  rcases eq_or_ne F0 ⊤ with hF0_top | hF0_ne_top
  · rw [hF0_top, EReal.top_add_of_ne_bot (sum_ereal_ne_bot Finset.univ G fun i _ ↦ hG_bot i)]
    exact le_top
  by_cases hG_top : ∃ i : Fin n, G i = ⊤
  · obtain ⟨i₀, hi₀_top⟩ := hG_top
    rw [sum_ereal_eq_top_of_ne_bot Finset.univ G (fun i _ ↦ hG_bot i)
      (Finset.mem_univ i₀) hi₀_top, EReal.add_top_of_ne_bot hF0_ne_bot]
    exact le_top
  push Not at hG_top
  have hF0'_ne_bot : F0' ≠ ⊥ := ereal_ne_bot_of_coe_sub_le hF0_ne_top hfy0
  have hG'_ne_bot : ∀ i : Fin n, G' i ≠ ⊥ := fun i ↦ ereal_ne_bot_of_coe_sub_le (hG_top i) (hfy i)
  rcases eq_or_ne F0' ⊤ with hF0'_top | hF0'_ne_top
  · rw [hF0'_top, EReal.neg_top, ereal_bot_sub]
    exact bot_le
  by_cases hG'_top : ∃ i : Fin n, G' i = ⊤
  · obtain ⟨i₀, hi₀_top⟩ := hG'_top
    rw [sum_ereal_eq_top_of_ne_bot Finset.univ G' (fun i _ ↦ hG'_ne_bot i)
      (Finset.mem_univ i₀) hi₀_top, ereal_sub_top]
    exact bot_le
  push Not at hG'_top
  have hF0_coe : F0 = (F0.toReal : EReal) := (EReal.coe_toReal hF0_ne_top hF0_ne_bot).symm
  have hF0'_coe : F0' = (F0'.toReal : EReal) := (EReal.coe_toReal hF0'_ne_top hF0'_ne_bot).symm
  have hG_coe : (∑ i : Fin n, G i) = ((∑ i : Fin n, (G i).toReal : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hG_top i) (hG_bot i)).symm,
      sum_ereal_coe]
  have hG'_coe : (∑ i : Fin n, G' i) = ((∑ i : Fin n, (G' i).toReal : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hG'_top i) (hG'_ne_bot i)).symm,
      sum_ereal_coe]
  have hfy0_real : inner ℝ (A x) (-u) - F0.toReal ≤ F0'.toReal := by
    rwa [hF0_coe, hF0'_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy0
  have hfy_real : ∀ i : Fin n, v i * x i - (G i).toReal ≤ (G' i).toReal := fun i ↦ by
    have hi := hfy i
    rwa [(EReal.coe_toReal (hG_top i) (hG_bot i)).symm,
      (EReal.coe_toReal (hG'_top i) (hG'_ne_bot i)).symm, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hi
  have hsum_real : (∑ i : Fin n, v i * x i) - (∑ i : Fin n, (G i).toReal) ≤
      ∑ i : Fin n, (G' i).toReal := by
    simpa only [Finset.sum_sub_distrib] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hfy_real i
  rw [hF0_coe, hF0'_coe, hG_coe, hG'_coe, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- Weak duality between the Fenchel–Rockafellar dual supremum $d^\nu$ and the convex node
relaxation infimum $r^\nu$: $d^\nu \le r^\nu$. -/
theorem nodeDualSup_le_nodeRelaxInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeDualSup f A h lam S₀ S₁ ≤ nodeRelaxInf f A h lam S₀ S₁ :=
  nodeDualSup_le f A h lam S₀ S₁ fun u ↦
    le_nodeRelaxInf f A h lam S₀ S₁ fun x ↦ nodeDualObj_le_nodeRelaxObjFun f A h lam S₀ S₁ x u

/-- Weak duality against the original node problem: $d^\nu \le p^\nu$. -/
theorem nodeDualSup_le_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeDualSup f A h lam S₀ S₁ ≤ nodeInf f A h lam S₀ S₁ :=
  (nodeDualSup_le_nodeRelaxInf f A h lam S₀ S₁).trans (nodeRelaxInf_le_nodeInf f A hh lam S₀ S₁)

/-- If $p^\star < p^\nu$, then every $x \in \mathcal{X}^\nu$ has objective value strictly above
$p^\star$. -/
theorem lt_obj_of_mem_nodeRegion_of_lt_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (hlt : nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nodeRegion S₀ S₁) :
    nodeInf f A h lam ∅ ∅ < f (A x) + ∑ i : Fin n, regFun h lam (x i) :=
  hlt.trans_le (nodeInf_le f A h lam S₀ S₁ hx)

/-- Exact branch-and-bound pruning condition: if $p^\star < p^\nu$, then no feasible point
$x \in \mathcal{X}^\nu$ can minimize the global objective over $\mathbb{R}^n$. -/
theorem pruning_of_lt_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (hlt : nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁) :
    ∀ x ∈ nodeRegion S₀ S₁,
      ¬ IsMinOn (fun y ↦ f (A y) + ∑ i : Fin n, regFun h lam (y i)) Set.univ x := by
  intro x hx hmin
  have hle : f (A x) + ∑ i : Fin n, regFun h lam (x i) ≤ nodeInf f A h lam ∅ ∅ :=
    le_nodeInf f A h lam ∅ ∅ fun y _ ↦ hmin (Set.mem_univ y)
  exact not_le_of_gt (lt_obj_of_mem_nodeRegion_of_lt_nodeInf f A h lam S₀ S₁ hlt hx) hle

/-- Relaxed branch-and-bound pruning condition: if $\tilde{p}^\nu \le p^\nu$ and
$p^\star \le \bar{p}$ with $\bar{p} < \tilde{p}^\nu$, then $p^\star < p^\nu$ and no feasible point
$x \in \mathcal{X}^\nu$ minimizes the global objective over $\mathbb{R}^n$. -/
theorem pruning_of_relaxed_bound {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) {LB UB : EReal}
    (hLB : LB ≤ nodeInf f A h lam S₀ S₁) (hUB : nodeInf f A h lam ∅ ∅ ≤ UB)
    (hlt : UB < LB) :
    nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁ ∧
      ∀ x ∈ nodeRegion S₀ S₁,
        ¬ IsMinOn (fun y ↦ f (A y) + ∑ i : Fin n, regFun h lam (y i)) Set.univ x := by
  have hnode : nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁ :=
    (hUB.trans_lt hlt).trans_le hLB
  exact ⟨hnode, pruning_of_lt_nodeInf f A h lam S₀ S₁ hnode⟩

/-- Convex-relaxation pruning condition: if $p^\star \le \bar{p} < r^\nu$, then
$p^\star < p^\nu$ and no feasible point $x \in \mathcal{X}^\nu$ minimizes the global objective. -/
theorem pruning_of_lt_nodeRelaxInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) {UB : EReal}
    (hUB : nodeInf f A h lam ∅ ∅ ≤ UB) (hlt : UB < nodeRelaxInf f A h lam S₀ S₁) :
    nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁ ∧
      ∀ x ∈ nodeRegion S₀ S₁,
        ¬ IsMinOn (fun y ↦ f (A y) + ∑ i : Fin n, regFun h lam (y i)) Set.univ x :=
  pruning_of_relaxed_bound f A h lam S₀ S₁ (nodeRelaxInf_le_nodeInf f A hh lam S₀ S₁) hUB hlt

/-- Dual-certificate pruning condition: if for some dual vector $u \in \mathbb{R}^m$ the dual
objective exceeds an upper bound $\bar{p} \ge p^\star$, then $p^\star < p^\nu$ and no feasible
point $x \in \mathcal{X}^\nu$ minimizes the global objective. -/
theorem pruning_of_lt_nodeDualObj {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) {UB : EReal}
    (hUB : nodeInf f A h lam ∅ ∅ ≤ UB) (hlt : UB < nodeDualObj f A h lam S₀ S₁ u) :
    nodeInf f A h lam ∅ ∅ < nodeInf f A h lam S₀ S₁ ∧
      ∀ x ∈ nodeRegion S₀ S₁,
        ¬ IsMinOn (fun y ↦ f (A y) + ∑ i : Fin n, regFun h lam (y i)) Set.univ x :=
  pruning_of_relaxed_bound f A h lam S₀ S₁
    ((le_nodeDualSup f A h lam S₀ S₁ u).trans (nodeDualSup_le_nodeInf f A hh lam S₀ S₁)) hUB hlt

end RelaxationDualityAndPruning

end Papers.arxiv_2506_03974
