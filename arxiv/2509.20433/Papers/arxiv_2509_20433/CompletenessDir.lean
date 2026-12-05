module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.SmDG
import Papers.arxiv_2509_20433.InvariancesExogMerge
import Papers.arxiv_2509_20433.InvariancesMerge
import Papers.arxiv_2509_20433.InvariancesSplit
import Papers.arxiv_2509_20433.InvariancesSpecial
import Papers.arxiv_2509_20433.InvariancesRedund
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Canonicalization Lifting and Directed-Structure Completeness for Observe&Do Equivalence

This module establishes the forward canonicalization lifting theorem for `canonicalize` and
`(slp D).canDAG`, shared probability-support and marginalization lemmas on canonical smDG graphs,
and the negative Observe&Do dominance results for differing self-loops and directed edges under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».obsAndDoEquiv_canonicalize`,
  `Papers.«arxiv-2509.20433».isToSpecial_canonicalize`,
  `Papers.«arxiv-2509.20433».obsAndDoEquiv_canDAG_slp`,
  `Papers.«arxiv-2509.20433».isLiftable_slp`
- `Papers.«arxiv-2509.20433».not_obsAndDoDominates_of_dirEdge_diff`
- `Papers.«arxiv-2509.20433».not_obsAndDoDominates_of_selfLoop_diff`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_smDG_captures_everything` (`Theorem 1`,
  `thm:diff-slp-implies-diff-model`).
- `arXiv:2509.20433`, `supp_arXiv.tex`, Section `app_diff_slp_diff_model`:
  `le_diff_self_loop` and `le_diff_directed_edge`. Our proof of
  `not_obsAndDoDominates_of_dirEdge_diff` intervenes via point distributions on `V^♯` to separate
  `xSharp a` from `xFlat b` whenever `¬ (slp D').dirGraph.Adj a b`, handling both `a = b` and
  `a ≠ b` uniformly.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-! ### Canonicalization Equivalence and Lift to `SmDG.canDAG (slp D)` -/

/-- The full canonicalization pipeline `canonicalize D` preserves Observe&Do equivalence. -/
theorem obsAndDoEquiv_canonicalize {V : Type u} [Fintype V] (D : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (canonicalize D) α := by
  let D₁ := exog (term D)
  let D₂ := mergeS (mergeM D₁)
  let D₃ := splitMtoS D₂
  let D₄ := toSpecial D₃
  let D₅ := rmvRedM D₄
  have hET₁ : D₁.toCausalGraph.IsExogTerm := isExogTerm_exog_term D
  have hM₂ : D₂.toCausalGraph.IsMerged := isMerged_mergeS_mergeM D₁
  have hSp₃ : D₃.toCausalGraph.IsSplit := isSplit_splitMtoS hM₂
  have hTS₄ : D₄.toCausalGraph.IsToSpecial := isToSpecial_toSpecial hSp₃
  have ⟨hNoInM₄, hNoOutS₄⟩ := (CausalGraph.isExogTerm_def D₄.toCausalGraph).mp hTS₄.1.1.1
  have hET₅ : D₅.toCausalGraph.IsExogTerm :=
    (CausalGraph.isExogTerm_def D₅.toCausalGraph).mpr
      ⟨fun u m h ↦ hNoInM₄ (CausalVertex.mapNonVis Subtype.val Subtype.val u) m.1 h,
       fun s w h ↦ hNoOutS₄ s.1 (CausalVertex.mapNonVis Subtype.val Subtype.val w) h⟩
  exact (((((obsAndDoEquiv_exog_term D α).trans (obsAndDoEquiv_mergeS_mergeM D₁ hET₁ α)).trans
    (obsAndDoEquiv_splitMtoS hM₂ α)).trans (obsAndDoEquiv_toSpecial hSp₃ α)).trans
    (obsAndDoEquiv_rmvRedM hTS₄.1.1.1 α)).trans (obsAndDoEquiv_rmvRedS hET₅ α)

/-- `canonicalize D` satisfies the Stage-4 `IsToSpecial` invariant. -/
theorem isToSpecial_canonicalize {V : Type u} [Fintype V] (D : CausalDAG V) :
    (canonicalize D).toCausalGraph.IsToSpecial :=
  isToSpecial_rmvRedS_rmvRedM (isToSpecial_toSpecial (isSplit_splitMtoS
    (isMerged_mergeS_mergeM (exog (term D)))))

private lemma canDAG_eq_of_smDG_eq {V : Type u} [Fintype V] {G₁ G₂ : SmDG V} (h : G₁ = G₂)
    (hL₁ : G₁.IsLiftable) :
    ∃ hL₂ : G₂.IsLiftable, G₁.canDAG hL₁ = G₂.canDAG hL₂ := by
  subst h; exact ⟨hL₁, rfl⟩

/-- Every causal DAG `D` has a liftable `slp D` and is Observe&Do equivalent to
`(slp D).canDAG`. -/
theorem obsAndDoEquiv_canDAG_slp {V : Type u} [Fintype V] (D : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ∃ hLift : (slp D).IsLiftable, ObsAndDoEquiv D ((slp D).canDAG hLift) α := by
  obtain ⟨hLift₀, hEq⟩ := obsAndDoEquiv_canDAG_of_isToSpecial (isToSpecial_canonicalize D) α
  obtain ⟨hLift, hCanEq⟩ := canDAG_eq_of_smDG_eq (slp_def D).symm hLift₀
  rw [hCanEq] at hEq
  exact ⟨hLift, (obsAndDoEquiv_canonicalize D α).trans hEq⟩

/-- The selected-latent projection `slp D` of every `CausalDAG V` is liftable. -/
theorem isLiftable_slp {V : Type u} [Fintype V] (D : CausalDAG V) : (slp D).IsLiftable :=
  (obsAndDoEquiv_canDAG_slp D (fun _ ↦ ULift.{0} (Fin 2))).1

/-- For any liftability proof `hLift : (slp D).IsLiftable`, `D` is Observe&Do equivalent to
`(slp D).canDAG hLift`. -/
theorem obsAndDoEquiv_canDAG_slp_lift {V : Type u} [Fintype V] (D : CausalDAG V)
    (hLift : (slp D).IsLiftable) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D ((slp D).canDAG hLift) α :=
  (obsAndDoEquiv_canDAG_slp D α).2

/-- Observe&Do dominance transfers along `D ↦ (slp D).canDAG`. -/
theorem obsAndDoDominates_canDAG_slp {V : Type u} [Fintype V] {D D' : CausalDAG V}
    (hLift : (slp D).IsLiftable) (hLift' : (slp D').IsLiftable)
    {α : V → Type v} [∀ a, Fintype (α a)] (hDom : ObsAndDoDominates D D' α) :
    ObsAndDoDominates ((slp D).canDAG hLift) ((slp D').canDAG hLift') α := by
  have h1 := obsAndDoEquiv_iff.mp (obsAndDoEquiv_canDAG_slp_lift D hLift α)
  have h2 := obsAndDoEquiv_iff.mp (obsAndDoEquiv_canDAG_slp_lift D' hLift' α)
  rw [obsAndDoDominates_iff] at hDom ⊢
  exact h1.symm.subset.trans (hDom.trans h2.subset)

/-! ### Shared Point-Intervention, Support, and Splitting Helpers -/

/-- Point-mass distribution `δ_{x₀}` on an arbitrary type `β`. -/
noncomputable def pointDist {β : Type*} (x₀ : β) (x : β) : ℝ :=
  indEq x x₀

@[simp]
lemma pointDist_apply {β : Type*} (x₀ x : β) : pointDist x₀ x = indEq x x₀ := by rfl

/-- `pointDist x₀` is a valid probability mass function on any `[Finite β]`. -/
lemma isProbMass_pointDist {β : Type*} [Finite β] (x₀ : β) : IsProbMass (pointDist x₀) := by
  classical
  have _ : Fintype β := Fintype.ofFinite β
  rw [isProbMass_iff_isProbDist, isProbDist_iff]
  refine ⟨fun x ↦ indEq_nonneg x x₀, ?_⟩
  simp only [pointDist_apply, indEq_eq_ite]
  simp

/-- Under a point intervention `pointDist xSharp`, `smiSelProb` simplifies to summing
`smiJointWeight P (pointDist xSharp) xSharp xFlat` over `xFlat`. -/
lemma smiSelProb_pointDist {V : Type u} [Fintype V] [DecidableEq V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (xSharp : ∀ a, α a) :
    smiSelProb P (pointDist xSharp) =
      ∑ xFlat : ∀ a, α a, smiJointWeight P (pointDist xSharp) xSharp xFlat := by
  classical
  rw [smiSelProb_def, tsum_fintype, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single xSharp (fun z _ hz ↦ ?_) fun h ↦ (h (Finset.mem_univ _)).elim)
  refine Finset.sum_eq_zero fun xFlat _ ↦ ?_
  rw [smiJointWeight_def, tsum_fintype]
  refine Finset.sum_eq_zero fun xM _ ↦ ?_
  rw [smiFullJoint_def, pointDist_apply, indEq_of_ne hz, zero_mul]

/-- Choose two everywhere-distinct sections `z0, z1 : ∀ a, α a` when every `α a` is nontrivial. -/
lemma exists_pair_ne_pi {V : Type u} {α : V → Type v} [∀ a, Nontrivial (α a)] :
    ∃ z0 z1 : ∀ a, α a, ∀ a, z0 a ≠ z1 a := by
  classical
  have hex : ∀ a : V, ∃ p : α a × α a, p.1 ≠ p.2 := fun a ↦
    let ⟨x, y, h⟩ := exists_pair_ne (α a); ⟨(x, y), h⟩
  exact ⟨fun a ↦ (hex a).choose.1, fun a ↦ (hex a).choose.2, fun a ↦ (hex a).choose_spec⟩

/-- `0 < smiJointWeight` holds when `0 < Q xSharp` and every factor of `smiFullJoint` at `xM`
is positive. -/
lemma smiJointWeight_pos_of_fullJoint_pos {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) {Q : (∀ a, α a) → ℝ}
    (hQ : IsProbMass Q) {xSharp xFlat : ∀ a, α a} {xM : ∀ m, P.αM m}
    (hpos : 0 < smiFullJoint P Q xSharp xFlat xM P.zeroS) :
    0 < smiJointWeight P Q xSharp xFlat := by
  classical
  rw [smiJointWeight_def, tsum_fintype]
  refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨xM, Finset.mem_univ _, hpos⟩
  rw [smiFullJoint_def]
  exact mul_nonneg (hQ.nonneg xSharp) (Finset.prod_nonneg fun w _ ↦ P.isCPT.nonneg w _ _)

/-- Extract a witness `xM` with `0 < smiFullJoint` from `0 < smiJointWeight`. -/
lemma exists_xM_pos_of_smiJointWeight_pos {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] {P : CausalParam G α} {Q : (∀ a, α a) → ℝ}
    {xSharp xFlat : ∀ a, α a} (hpos : 0 < smiJointWeight P Q xSharp xFlat) :
    ∃ xM : ∀ m, P.αM m, 0 < smiFullJoint P Q xSharp xFlat xM P.zeroS := by
  classical
  rw [smiJointWeight_def, tsum_fintype] at hpos
  by_contra hnone
  push Not at hnone
  have hle : (∑ xM : ∀ m, P.αM m, smiFullJoint P Q xSharp xFlat xM P.zeroS) ≤ 0 :=
    Finset.sum_nonpos fun xM _ ↦ hnone xM
  exact hpos.not_ge hle

/-- Unpack positivity of all `Q`, `.vis`, `.marg`, and `.sel` factors from `0 < smiFullJoint`. -/
lemma fullJoint_pos_factors {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {P : CausalParam G α} {Q : (∀ a, α a) → ℝ} (hQ : IsProbMass Q)
    {xSharp xFlat : ∀ a, α a} {xM : ∀ m, P.αM m}
    (hpos : 0 < smiFullJoint P Q xSharp xFlat xM P.zeroS) :
    0 < Q xSharp ∧
      (∀ a : V, xFlat a = P.visFun a (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)) ∧
      (∀ m : G.M, 0 < P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (xM m)) ∧
      (∀ s : G.S, 0 < P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.zeroS s)) := by
  classical
  rw [smiFullJoint_def] at hpos
  have hQnn := hQ.nonneg xSharp
  have hQpos : 0 < Q xSharp := by
    by_contra hle
    have hq0 : Q xSharp = 0 := le_antisymm (not_lt.mp hle) hQnn
    rw [hq0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hWpos : ∀ w : G.Vertex,
      0 < P.K w (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.mkAssign xFlat xM P.zeroS w) := by
    intro w
    by_contra hle
    have hw0 : P.K w (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS w) = 0 :=
      le_antisymm (not_lt.mp hle) (P.isCPT.nonneg w _ _)
    have hp0 : (∏ u : G.Vertex, P.K u (fun u' ↦ P.mkAssign xSharp xM P.zeroS u'.1)
        (P.mkAssign xFlat xM P.zeroS u)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) hw0
    rw [hp0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hQpos, fun a ↦ ?_, fun m ↦ ?_, fun s ↦ ?_⟩
  · have ha := hWpos (.vis a)
    rw [CausalParam.mkAssign_vis, P.K_vis_apply] at ha
    by_contra hne
    rw [indEq_of_ne hne] at ha
    exact lt_irrefl 0 ha
  · have hm := hWpos (.marg m)
    rwa [CausalParam.mkAssign_marg] at hm
  · have hs := hWpos (.sel s)
    rwa [CausalParam.mkAssign_sel] at hs

/-- Construct `0 < smiFullJoint` from `0 < Q xSharp` and positivity of `.marg`/`.sel` kernels when
`xFlat` matches `P.visFun`. -/
lemma smiFullJoint_pos_of_factors {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {P : CausalParam G α} {Q : (∀ a, α a) → ℝ}
    {xSharp xFlat : ∀ a, α a} {xM : ∀ m, P.αM m}
    (hQ : 0 < Q xSharp)
    (hVis : ∀ a : V, xFlat a = P.visFun a (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1))
    (hMarg : ∀ m : G.M, 0 < P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (xM m))
    (hSel : ∀ s : G.S, 0 < P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.zeroS s)) :
    0 < smiFullJoint P Q xSharp xFlat xM P.zeroS := by
  rw [smiFullJoint_def]
  refine mul_pos hQ (Finset.prod_pos fun w _ ↦ ?_)
  cases w with
  | vis a => rw [CausalParam.mkAssign_vis, P.K_vis_apply, hVis a, indEq_self]; exact zero_lt_one
  | marg m => rw [CausalParam.mkAssign_marg]; exact hMarg m
  | sel s => rw [CausalParam.mkAssign_sel]; exact hSel s

/-- Equivalence splitting a Pi type `∀ i, β i` by a predicate `p : ι → Prop`. -/
def splitSubtypeEquiv {ι : Type*} (p : ι → Prop) [DecidablePred p] (β : ι → Type*) :
    (∀ i, β i) ≃ (∀ i : {i // p i}, β i.1) × (∀ i : {i // ¬ p i}, β i.1) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun q i := if h : p i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
  left_inv f := funext fun i ↦ by dsimp only; split_ifs <;> rfl
  right_inv q := Prod.ext
    (funext fun ⟨i, hi⟩ ↦ by dsimp only; simp [hi])
    (funext fun ⟨i, hi⟩ ↦ by dsimp only; simp [hi])

lemma splitSubtypeEquiv_symm_pos {ι : Type*} (p : ι → Prop) [DecidablePred p] (β : ι → Type*)
    (q₁ : ∀ i : {i // p i}, β i.1) (q₂ : ∀ i : {i // ¬ p i}, β i.1) {i : ι} (hi : p i) :
    (splitSubtypeEquiv p β).symm (q₁, q₂) i = q₁ ⟨i, hi⟩ := by
  change (if h : p i then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩) = q₁ ⟨i, hi⟩
  simp [hi]

lemma splitSubtypeEquiv_symm_neg {ι : Type*} (p : ι → Prop) [DecidablePred p] (β : ι → Type*)
    (q₁ : ∀ i : {i // p i}, β i.1) (q₂ : ∀ i : {i // ¬ p i}, β i.1) {i : ι} (hi : ¬ p i) :
    (splitSubtypeEquiv p β).symm (q₁, q₂) i = q₂ ⟨i, hi⟩ := by
  change (if h : p i then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩) = q₂ ⟨i, hi⟩
  simp [hi]

/-- Summing `∏ a, indEq (xFlat a) (f a)` weighted by `indEq (xFlat b) yb` over all `xFlat`
isolates `indEq yb (f b)`. -/
lemma sum_indEq_coord_prod {V : Type u} [Fintype V] [DecidableEq V] {α : V → Type v}
    [∀ a, Fintype (α a)] (b : V) (yb : α b) (f : ∀ a, α a) :
    (∑ xFlat : ∀ a, α a, indEq (xFlat b) yb * ∏ a : V, indEq (xFlat a) (f a)) =
      indEq yb (f b) := by
  classical
  let e := splitPiEquiv α b
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single yb]
  · simp_rw [show ∀ g, e (yb, g) b = yb from fun g ↦ splitPiEquiv_self α b yb g,
      indEq_self, one_mul]
    have hprod : ∀ g : (∀ j : {j // j ≠ b}, α j.1),
        (∏ a : V, indEq (e (yb, g) a) (f a)) =
          indEq yb (f b) * ∏ j : {j // j ≠ b}, indEq (g j) (f j.1) := fun g ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
        show e (yb, g) b = yb from splitPiEquiv_self α b yb g, prod_erase_eq_subtype]
      exact congrArg (indEq yb (f b) * ·) (Finset.prod_congr rfl fun j _ ↦ by
        rw [show e (yb, g) j.1 = g j from splitPiEquiv_ne α b yb g j.2])
    rw [Finset.sum_congr rfl fun g _ ↦ hprod g, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (j : {j // j ≠ b}) (x : α j.1) ↦ indEq x (f j.1))]
    have h1 : ∀ j : {j // j ≠ b}, (∑ x : α j.1, indEq x (f j.1)) = 1 := fun j ↦ by
      rw [Finset.sum_eq_single (f j.1)]
      · exact indEq_self _
      · exact fun x _ hx ↦ indEq_of_ne hx
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    simp_rw [h1, Finset.prod_const_one, mul_one]
  · intro x _ hx
    exact Finset.sum_eq_zero fun g _ ↦ by
      rw [show e (x, g) b = x from splitPiEquiv_self α b x g, indEq_of_ne hx, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ yb)).elim

/-- Every `G.canGraph` satisfies `IsExogTerm`. -/
lemma isExogTerm_canGraph {V : Type u} [Fintype V] (G : SmDG V) : G.canGraph.IsExogTerm :=
  (SmDG.canGraph_isToSpecial G).1.1.1

/-! ### `le_diff_directed_edge` and `le_diff_self_loop` -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fin2_eq_of_eq_one_iff (x y : Fin 2) : (x = 1 ↔ y = 1) → x = y := by
  fin_cases x <;> fin_cases y <;> simp

private lemma exists_witness_dirEdge {V : Type u} [Fintype V] [DecidableEq V] (G : SmDG V)
    (hLift : G.IsLiftable) {a b : V} (hab : G.dirGraph.Adj a b) (α : V → Type v)
    [∀ c, Fintype (α c)] (z0 z1 : ∀ c, α c) (hz01 : ∀ c, z0 c ≠ z1 c) :
    ∃ P : CausalParam (G.canDAG hLift).toCausalGraph α,
      let Q₀ := pointDist z0
      let Q₁ := pointDist (fun c ↦ if c = a then z1 c else z0 c)
      0 < smiSelProb P Q₀ ∧ 0 < smiSelProb P Q₁ ∧
      (∑ xFlat : ∀ c, α c, indEq (xFlat b) (z0 b) * smiDist P Q₀ (z0, xFlat)) = 1 ∧
      (∑ xFlat : ∀ c, α c, indEq (xFlat b) (z0 b) *
        smiDist P Q₁ (fun c ↦ if c = a then z1 c else z0 c, xFlat)) = 0 := by
  classical
  let D := G.canDAG hLift
  let xSharp₀ : ∀ c, α c := z0
  let xSharp₁ : ∀ c, α c := fun c ↦ if c = a then z1 c else z0 c
  let z1_at_b : ∀ c, α c := fun c ↦ if c = b then z1 c else z0 c
  have hxSharp₁_a : xSharp₁ a = z1 a := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hz1_at_b_b : z1_at_b b = z1 b := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  by_cases hOrd : G.IsOrdinaryEdge a b
  · let αM : D.M → Type (max u v) := fun _ ↦ ULift.{max u v} PUnit
    let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
    let visF : ∀ c : V, (∀ u : D.graph.inNeighborSet (.vis c),
        causalSpaceFamily α αM αS u.1) → α c := fun c pa ↦
      if hc : c = b then
        if (pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (hc ▸ hOrd)⟩).down = z1 a
        then z1 c else z0 c
      else z0 c
    let margK : ∀ m : D.M, (∀ u : D.graph.inNeighborSet (.marg m),
        causalSpaceFamily α αM αS u.1) → αM m → ℝ := fun _ _ _ ↦ 1
    let selK : ∀ s : D.S, (∀ u : D.graph.inNeighborSet (.sel s),
        causalSpaceFamily α αM αS u.1) → αS s → ℝ := fun _ _ ↦ bernoulliULift 1
    let P : CausalParam D.toCausalGraph α :=
      CausalParam.ofKernels αM αS (fun _ ↦ ULift.up 0) visF margK selK
        (fun _ _ ↦ isProbDist_const_one) (fun _ _ ↦ isProbDist_bernoulliULift zero_le_one le_rfl)
    have hK_vis : ∀ c pa (y : α c), P.K (.vis c) pa (ULift.up y) = indEq y (visF c pa) :=
      fun c pa y ↦ CausalParam.ofKernelsK_vis visF margK selK c pa (ULift.up y)
    have hK_marg : ∀ m pa y, P.K (.marg m) pa y = margK m pa y := fun m pa y ↦
      CausalParam.ofKernelsK_marg visF margK selK m pa y
    have hK_sel : ∀ s pa y, P.K (.sel s) pa y = selK s pa y := fun s pa y ↦
      CausalParam.ofKernelsK_sel visF margK selK s pa y
    have hJW : ∀ xSharp xFlat (target : ∀ c, α c),
        (∀ xM, visF b (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) = target b) →
        (∀ c ≠ b, target c = z0 c) →
        smiJointWeight P (pointDist xSharp) xSharp xFlat = indEq xFlat target := by
      intro xSharp xFlat target htb htc
      rw [smiJointWeight_def, tsum_fintype]
      have hU : Unique (∀ m : D.M, P.αM m) :=
        ⟨⟨fun _ ↦ ULift.up PUnit.unit⟩, fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
      rw [Fintype.sum_unique, smiFullJoint_def, pointDist_apply, indEq_self, one_mul,
        prod_causalVertex]
      have hM1 : (∏ m : D.M, P.K (.marg m) (fun u ↦ P.mkAssign xSharp default P.zeroS u.1)
          (P.mkAssign xFlat default P.zeroS (.marg m))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by rw [CausalParam.mkAssign_marg, hK_marg]
      have hS1 : (∏ s : D.S, P.K (.sel s) (fun u ↦ P.mkAssign xSharp default P.zeroS u.1)
          (P.mkAssign xFlat default P.zeroS (.sel s))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by
          rw [CausalParam.mkAssign_sel, hK_sel]
          exact bernoulliULift_zero 1
      have hV : (∏ c : V, P.K (.vis c) (fun u ↦ P.mkAssign xSharp default P.zeroS u.1)
          (P.mkAssign xFlat default P.zeroS (.vis c))) = indEq xFlat target := by
        have hEq : (∏ c : V, P.K (.vis c) (fun u ↦ P.mkAssign xSharp default P.zeroS u.1)
            (P.mkAssign xFlat default P.zeroS (.vis c))) = ∏ c : V, indEq (xFlat c) (target c) :=
          Finset.prod_congr rfl fun c _ ↦ by
            rw [CausalParam.mkAssign_vis, hK_vis]
            by_cases hc : c = b
            · subst hc; rw [htb default]
            · simp [visF, hc, htc c hc]
        rw [hEq]
        by_cases hxt : xFlat = target
        · subst hxt; simp [indEq_self]
        · obtain ⟨c, hc⟩ : ∃ c, xFlat c ≠ target c := by
            by_contra hall; push Not at hall; exact hxt (funext hall)
          have h0 : indEq (xFlat c) (target c) = 0 := indEq_of_ne hc
          rw [indEq_of_ne hxt, Finset.prod_eq_zero (Finset.mem_univ c) h0]
      rw [hV, hM1, hS1, mul_one, mul_one]
    have hJW₀ : ∀ xFlat, smiJointWeight P (pointDist xSharp₀) xSharp₀ xFlat = indEq xFlat z0 :=
      fun xFlat ↦ hJW xSharp₀ xFlat z0 (fun _ ↦ by simp [visF, xSharp₀, hz01 a]) (fun _ _ ↦ rfl)
    have hJW₁ : ∀ xFlat, smiJointWeight P (pointDist xSharp₁) xSharp₁ xFlat =
        indEq xFlat z1_at_b := fun xFlat ↦
      hJW xSharp₁ xFlat z1_at_b (fun _ ↦ by simp [visF, hxSharp₁_a, hz1_at_b_b])
        (fun c hc ↦ ite_eq_right_iff.mpr fun h ↦ (hc h).elim)
    have hSel₀ : smiSelProb P (pointDist xSharp₀) = 1 := by
      rw [smiSelProb_pointDist]; simp_rw [hJW₀, indEq_eq_ite]; simp
    have hSel₁ : smiSelProb P (pointDist xSharp₁) = 1 := by
      rw [smiSelProb_pointDist]; simp_rw [hJW₁, indEq_eq_ite]; simp
    refine ⟨P, hSel₀ ▸ zero_lt_one, hSel₁ ▸ zero_lt_one, ?_, ?_⟩
    · simp only [smiDist_apply]
      rw [Finset.sum_eq_single z0 (fun x _ hx ↦ by
          rw [show smiJointWeight P (pointDist z0) z0 x = indEq x z0 from hJW₀ x,
            indEq_of_ne hx, zero_div, mul_zero]) (fun h ↦ (h (Finset.mem_univ z0)).elim),
        show smiJointWeight P (pointDist z0) z0 z0 = indEq z0 z0 from hJW₀ z0,
        show smiSelProb P (pointDist z0) = 1 from hSel₀]
      simp [indEq_self]
    · simp only [smiDist_apply]
      rw [Finset.sum_eq_single z1_at_b (fun x _ hx ↦ by
          rw [show smiJointWeight P (pointDist xSharp₁) xSharp₁ x = indEq x z1_at_b from hJW₁ x,
            indEq_of_ne hx, zero_div, mul_zero]) (fun h ↦ (h (Finset.mem_univ z1_at_b)).elim),
        hz1_at_b_b, indEq_of_ne (hz01 b).symm, zero_mul]
  · have hSp : G.IsSpecialEdge a b := by
      rw [SmDG.isOrdinaryEdge_iff] at hOrd; push Not at hOrd
      exact G.isSpecialEdge_iff.mpr ⟨hab, hOrd hab⟩
    let e₀ : G.SpecialEdgeType := ⟨(a, b), hSp⟩
    let αM : D.M → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
    let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
    let m₀ : D.M := .inl e₀
    let s₀ : D.S := .inl e₀
    have hm₀_vis : D.graph.Adj (.marg m₀) (.vis b) := rfl
    have ha_sel : D.graph.Adj (.vis a) (.sel s₀) := rfl
    have hm₀_sel : D.graph.Adj (.marg m₀) (.sel s₀) := rfl
    let visF : ∀ c : V, (∀ u : D.graph.inNeighborSet (.vis c),
        causalSpaceFamily α αM αS u.1) → α c := fun c pa ↦
      if hc : c = b then
        if (pa ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr (hc ▸ hm₀_vis)⟩).down = 1
        then z1 c else z0 c
      else z0 c
    let margK : ∀ m : D.M, (∀ u : D.graph.inNeighborSet (.marg m),
        causalSpaceFamily α αM αS u.1) → αM m → ℝ := fun m _ ↦
      if m = m₀ then bernoulliULift (1 / 2) else bernoulliULift 1
    let selK : ∀ s : D.S, (∀ u : D.graph.inNeighborSet (.sel s),
        causalSpaceFamily α αM αS u.1) → αS s → ℝ := fun s pa ↦
      if hs : s = s₀ then
        bernoulliULift (if ((pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (hs ▸ ha_sel)⟩).down =
          z1 a ↔ (pa ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr (hs ▸ hm₀_sel)⟩).down = 1)
          then 1 else 0)
      else bernoulliULift 1
    let P : CausalParam D.toCausalGraph α :=
      CausalParam.ofKernels αM αS (fun _ ↦ ULift.up 0) visF margK selK
        (fun m _ ↦ by
          dsimp only [margK]; split_ifs
          · exact isProbDist_bernoulliULift (by norm_num) (by norm_num)
          · exact isProbDist_bernoulliULift zero_le_one le_rfl)
        (fun s _ ↦ by
          dsimp only [selK]; split_ifs <;>
            exact isProbDist_bernoulliULift (by norm_num) (by norm_num))
    have hK_vis : ∀ c pa (y : α c), P.K (.vis c) pa (ULift.up y) = indEq y (visF c pa) :=
      fun c pa y ↦ CausalParam.ofKernelsK_vis visF margK selK c pa (ULift.up y)
    have hK_marg : ∀ m pa y, P.K (.marg m) pa y = margK m pa y := fun m pa y ↦
      CausalParam.ofKernelsK_marg visF margK selK m pa y
    have hK_sel : ∀ s pa y, P.K (.sel s) pa y = selK s pa y := fun s pa y ↦
      CausalParam.ofKernelsK_sel visF margK selK s pa y
    have hJW : ∀ (xSharp xFlat : ∀ c, α c) (t₀ : Fin 2) (target : ∀ c, α c),
        (xSharp a = z1 a ↔ t₀ = 1) →
        (target b = if t₀ = 1 then z1 b else z0 b) → (∀ c ≠ b, target c = z0 c) →
        smiJointWeight P (pointDist xSharp) xSharp xFlat = (1 / 2 : ℝ) * indEq xFlat target := by
      intro xSharp xFlat t₀ target ht₀ htb htc
      let xM₀ : ∀ m : D.M, P.αM m := fun m ↦ if m = m₀ then ULift.up t₀ else ULift.up 0
      rw [smiJointWeight_def, tsum_fintype, Finset.sum_eq_single xM₀]
      · rw [smiFullJoint_def, pointDist_apply, indEq_self, one_mul, prod_causalVertex]
        have hM : (∏ m : D.M, P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
              (P.mkAssign xFlat xM₀ P.zeroS (.marg m))) = 1 / 2 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
          have h0 : P.K (.marg m₀) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
              (P.mkAssign xFlat xM₀ P.zeroS (.marg m₀)) = 1 / 2 := by
            rw [CausalParam.mkAssign_marg, hK_marg]; simp only [margK, ↓reduceIte, xM₀]
            rcases fin2_cases t₀ with rfl | rfl
            · rw [bernoulliULift_zero]
            · rw [bernoulliULift_one]; norm_num
          have h1 : (∏ m ∈ Finset.univ.erase m₀,
              P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
                (P.mkAssign xFlat xM₀ P.zeroS (.marg m))) = 1 :=
            Finset.prod_eq_one fun m hm ↦ by
              have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
              rw [CausalParam.mkAssign_marg, hK_marg]; simp only [margK, hne, ↓reduceIte, xM₀]
              exact bernoulliULift_zero 1
          rw [h0, h1, mul_one]
        have hS : (∏ s : D.S, P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
              (P.mkAssign xFlat xM₀ P.zeroS (.sel s))) = 1 := by
          refine Finset.prod_eq_one fun s _ ↦ ?_
          rw [CausalParam.mkAssign_sel, hK_sel, show P.zeroS s = ULift.up 0 from rfl]
          dsimp only [selK]
          by_cases hs : s = s₀
          · rw [dite_eq_left_of_eq_true (eq_true hs)]
            simp only [CausalParam.mkAssign_vis, CausalParam.mkAssign_marg]
            simp [xM₀, ht₀]
          · rw [dite_eq_right_of_eq_false (eq_false hs)]; exact bernoulliULift_zero 1
        have hV : (∏ c : V, P.K (.vis c) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
            (P.mkAssign xFlat xM₀ P.zeroS (.vis c))) = indEq xFlat target := by
          have hEq : (∏ c : V, P.K (.vis c) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
              (P.mkAssign xFlat xM₀ P.zeroS (.vis c))) = ∏ c : V, indEq (xFlat c) (target c) :=
            Finset.prod_congr rfl fun c _ ↦ by
              rw [CausalParam.mkAssign_vis, hK_vis]
              by_cases hc : c = b
              · subst hc; dsimp only [visF]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
                simp only [CausalParam.mkAssign_marg]; simp [xM₀, htb]
              · dsimp only [visF]; rw [dite_eq_right_of_eq_false (eq_false hc), htc c hc]
          rw [hEq]
          by_cases hxt : xFlat = target
          · subst hxt; simp [indEq_self]
          · obtain ⟨c, hc⟩ : ∃ c, xFlat c ≠ target c := by
              by_contra hall; push Not at hall; exact hxt (funext hall)
            have h0 : indEq (xFlat c) (target c) = 0 := indEq_of_ne hc
            rw [indEq_of_ne hxt, Finset.prod_eq_zero (Finset.mem_univ c) h0]
        rw [hV, hM, hS, mul_one]; ring
      · intro xM _ hne
        rw [smiFullJoint_def, prod_causalVertex]
        by_cases hOther : ∃ m : D.M, m ≠ m₀ ∧ xM m ≠ ULift.up 0
        · obtain ⟨m, hm, hxm⟩ := hOther
          have hKm : P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
              (P.mkAssign xFlat xM P.zeroS (.marg m)) = 0 := by
            rw [CausalParam.mkAssign_marg, hK_marg]; simp only [margK, hm, ↓reduceIte]
            rcases hxm_val : xM m with ⟨xm⟩
            rcases fin2_cases xm with rfl | rfl
            · exact (hxm hxm_val).elim
            · rw [bernoulliULift_one]; ring
          rw [Finset.prod_eq_zero (Finset.mem_univ m) hKm, mul_zero, zero_mul, mul_zero]
        · push Not at hOther
          have hNe₀ : (xM m₀).down ≠ t₀ := fun h ↦ hne (funext fun m ↦ by
            by_cases hm : m = m₀
            · subst hm; exact ULift.ext (by simp [xM₀, h])
            · simp [xM₀, hm, hOther m hm])
          have hKs : P.K (.sel s₀) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
              (P.mkAssign xFlat xM P.zeroS (.sel s₀)) = 0 := by
            rw [CausalParam.mkAssign_sel, hK_sel, show P.zeroS s₀ = ULift.up 0 from rfl]
            dsimp only [selK]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            simp only [CausalParam.mkAssign_vis, CausalParam.mkAssign_marg]
            have hiff : ¬ (xSharp a = z1 a ↔ (xM m₀).down = 1) := fun h ↦
              hNe₀ (fin2_eq_of_eq_one_iff _ _ (h.symm.trans ht₀))
            simp [hiff]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hKs, mul_zero, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ xM₀)).elim
    have hJW₀ : ∀ xFlat, smiJointWeight P (pointDist xSharp₀) xSharp₀ xFlat =
        (1 / 2 : ℝ) * indEq xFlat z0 := fun xFlat ↦
      hJW xSharp₀ xFlat 0 z0 (by simp [xSharp₀, hz01 a]) (by simp) (fun _ _ ↦ rfl)
    have hJW₁ : ∀ xFlat, smiJointWeight P (pointDist xSharp₁) xSharp₁ xFlat =
        (1 / 2 : ℝ) * indEq xFlat z1_at_b := fun xFlat ↦
      hJW xSharp₁ xFlat 1 z1_at_b (by simp [hxSharp₁_a]) (by simp [hz1_at_b_b])
        (fun c hc ↦ ite_eq_right_iff.mpr fun h ↦ (hc h).elim)
    have hSel₀ : smiSelProb P (pointDist xSharp₀) = 1 / 2 := by
      rw [smiSelProb_pointDist]; simp_rw [hJW₀, ← Finset.mul_sum]; simp [indEq_eq_ite]
    have hSel₁ : smiSelProb P (pointDist xSharp₁) = 1 / 2 := by
      rw [smiSelProb_pointDist]; simp_rw [hJW₁, ← Finset.mul_sum]; simp [indEq_eq_ite]
    refine ⟨P, hSel₀ ▸ (by norm_num), hSel₁ ▸ (by norm_num), ?_, ?_⟩
    · simp only [smiDist_apply]
      change (∑ xFlat : ∀ c, α c, indEq (xFlat b) (z0 b) *
        (smiJointWeight P (pointDist xSharp₀) xSharp₀ xFlat /
          smiSelProb P (pointDist xSharp₀))) = 1
      simp_rw [hJW₀, hSel₀]
      rw [Finset.sum_eq_single z0 (fun x _ hx ↦ by simp [indEq_of_ne hx])
        (fun h ↦ (h (Finset.mem_univ z0)).elim)]
      simp [indEq_self]
    · simp only [smiDist_apply]
      change (∑ xFlat : ∀ c, α c, indEq (xFlat b) (z0 b) *
        (smiJointWeight P (pointDist xSharp₁) xSharp₁ xFlat /
          smiSelProb P (pointDist xSharp₁))) = 0
      simp_rw [hJW₁, hSel₁]
      rw [Finset.sum_eq_single z1_at_b (fun x _ hx ↦ by simp [indEq_of_ne hx])
        (fun h ↦ (h (Finset.mem_univ z1_at_b)).elim), hz1_at_b_b, indEq_of_ne (hz01 b).symm,
        zero_mul]

private lemma margin_dirEdge_invariant {V : Type u} [Fintype V] [DecidableEq V] (G' : SmDG V)
    (hLift' : G'.IsLiftable) {a b : V} (hnot : ¬ G'.dirGraph.Adj a b) {α : V → Type v}
    [∀ c, Fintype (α c)] (P' : CausalParam (G'.canDAG hLift').toCausalGraph α)
    (xSharp₀ xSharp₁ : ∀ c, α c) (hAgree : ∀ c, c ≠ a → xSharp₁ c = xSharp₀ c)
    (hpos₀ : 0 < smiSelProb P' (pointDist xSharp₀))
    (hpos₁ : 0 < smiSelProb P' (pointDist xSharp₁)) (yb : α b) :
    (∑ xFlat : ∀ c, α c, indEq (xFlat b) yb * smiDist P' (pointDist xSharp₀) (xSharp₀, xFlat)) =
      ∑ xFlat : ∀ c, α c, indEq (xFlat b) yb * smiDist P' (pointDist xSharp₁) (xSharp₁, xFlat) := by
  classical
  let D' := G'.canDAG hLift'
  have ⟨hNoInM, hNoOutS⟩ :=
    (CausalGraph.isExogTerm_def D'.toCausalGraph).mp (isExogTerm_canGraph G')
  have hMM : ∀ m₁ m₂ : D'.M, D'.toCausalGraph.SharesSelChild m₁ m₂ → m₁ = m₂ :=
    (SmDG.canGraph_isToSpecial G').1.1.2.1
  let Mb : D'.M → Prop := fun m ↦ D'.graph.Adj (.marg m) (.vis b)
  let Sb : D'.S → Prop := fun s ↦ ∃ m, Mb m ∧ D'.graph.Adj (.marg m) (.sel s)
  let eM := splitSubtypeEquiv Mb P'.αM
  let xM₀_ref : ∀ m : {m // Mb m}, P'.αM m.1 := fun m ↦ (P'.instNonemptyαM m.1).some
  let xMr_ref : ∀ m : {m // ¬ Mb m}, P'.αM m.1 := fun m ↦ (P'.instNonemptyαM m.1).some
  have hvis_eq : ∀ (xSharp : ∀ c, α c) (hAg : ∀ c, c ≠ a → xSharp c = xSharp₀ c)
      (xMb : ∀ m : {m // Mb m}, P'.αM m.1) (xMr : ∀ m : {m // ¬ Mb m}, P'.αM m.1),
      P'.visFun b (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) =
        P'.visFun b (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1) := by
    intro xSharp hAg xMb xMr
    congr 1; funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s
    · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      have hne : c ≠ a := fun hca ↦
        hnot (hca ▸ (G'.isOrdinaryEdge_iff.mp (Digraph.mem_inNeighborSet_iff.mp hu)).1)
      rw [hAg c hne]
    · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
      have hm : Mb m := Digraph.mem_inNeighborSet_iff.mp hu
      rw [splitSubtypeEquiv_symm_pos Mb P'.αM xMb xMr hm,
        splitSubtypeEquiv_symm_pos Mb P'.αM xMb xMr_ref hm]
    · exact (hNoOutS s (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  have hsel_b_eq : ∀ (xSharp : ∀ c, α c) (hAg : ∀ c, c ≠ a → xSharp c = xSharp₀ c)
      (xMb : ∀ m : {m // Mb m}, P'.αM m.1) (xMr : ∀ m : {m // ¬ Mb m}, P'.αM m.1)
      (s : D'.S), Sb s →
      P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (P'.zeroS s) =
        P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1)
          (P'.zeroS s) := by
    intro xSharp hAg xMb xMr s hs
    congr 1; funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s'
    · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      have hne : c ≠ a := fun hca ↦ by
        obtain ⟨m, hm, hms⟩ := hs
        have hdir : (slpOfGraph G'.canGraph).dirGraph.Adj a b :=
          Or.inr ⟨m, s, hca ▸ Digraph.mem_inNeighborSet_iff.mp hu, hms, hm⟩
        exact hnot ((slpOfGraph_canGraph_eq G') ▸ hdir)
      rw [hAg c hne]
    · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
      obtain ⟨m₀, hm₀, hm₀s⟩ := hs
      have hm : Mb m := (hMM m m₀ ⟨s, Digraph.mem_inNeighborSet_iff.mp hu, hm₀s⟩) ▸ hm₀
      rw [splitSubtypeEquiv_symm_pos Mb P'.αM xMb xMr hm,
        splitSubtypeEquiv_symm_pos Mb P'.αM xMb xMr_ref hm]
    · exact (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  have hsel_rest_eq : ∀ (xSharp : ∀ c, α c) (xMb : ∀ m : {m // Mb m}, P'.αM m.1)
      (xMr : ∀ m : {m // ¬ Mb m}, P'.αM m.1) (s : D'.S), ¬ Sb s →
      P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (P'.zeroS s) =
        P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp (eM.symm (xM₀_ref, xMr)) P'.zeroS u.1)
          (P'.zeroS s) := by
    intro xSharp xMb xMr s hns
    congr 1; funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s'
    · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
    · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
      have hnm : ¬ Mb m := fun hm ↦ hns ⟨m, hm, Digraph.mem_inNeighborSet_iff.mp hu⟩
      rw [splitSubtypeEquiv_symm_neg Mb P'.αM xMb xMr hnm,
        splitSubtypeEquiv_symm_neg Mb P'.αM xM₀_ref xMr hnm]
    · exact (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  have hmarg_eq : ∀ (xSharp : ∀ c, α c) (xM : ∀ m : D'.M, P'.αM m) (m : D'.M),
      P'.K (.marg m) (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (xM m) =
        P'.K (.marg m) (fun u ↦ (hNoInM u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim)
          (xM m) := fun xSharp xM m ↦
    congrArg (fun pa ↦ P'.K (.marg m) pa (xM m))
      (funext fun u ↦ (hNoInM u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim)
  let A (y : α b) : ℝ :=
    ∑ xMb : (∀ m : {m // Mb m}, P'.αM m.1),
      indEq y (P'.visFun b (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1)) *
      (∏ m : {m // Mb m}, P'.K (.marg m.1)
        (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMb m)) *
      (∏ s : {s // Sb s}, P'.K (.sel s.1)
        (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1) (P'.zeroS s.1))
  let B (xSharp : ∀ c, α c) : ℝ :=
    ∑ xMr : (∀ m : {m // ¬ Mb m}, P'.αM m.1),
      (∏ m : {m // ¬ Mb m}, P'.K (.marg m.1)
        (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMr m)) *
      (∏ s : {s // ¬ Sb s}, P'.K (.sel s.1)
        (fun u ↦ P'.mkAssign xSharp (eM.symm (xM₀_ref, xMr)) P'.zeroS u.1) (P'.zeroS s.1))
  have hFactor : ∀ (xSharp : ∀ c, α c) (hAg : ∀ c, c ≠ a → xSharp c = xSharp₀ c) (y : α b),
      (∑ xFlat : ∀ c, α c, indEq (xFlat b) y * smiJointWeight P' (pointDist xSharp) xSharp xFlat) =
        A y * B xSharp := by
    intro xSharp hAg y
    simp only [smiJointWeight_def, tsum_fintype, smiFullJoint_def, pointDist_apply, indEq_self,
      one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hVsum : ∀ xM : (∀ m, P'.αM m),
        (∑ xFlat : ∀ c, α c, indEq (xFlat b) y * ∏ w : D'.Vertex,
          P'.K w (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1)
            (P'.mkAssign xFlat xM P'.zeroS w)) =
        indEq y (P'.visFun b (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1)) *
          (∏ m : D'.M, P'.K (.marg m) (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (xM m)) *
          (∏ s : D'.S,
            P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (P'.zeroS s)) := by
      intro xM
      have hterm : ∀ xFlat : ∀ c, α c,
          (∏ w : D'.Vertex, P'.K w (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1)
              (P'.mkAssign xFlat xM P'.zeroS w)) =
            (∏ c : V, indEq (xFlat c)
              (P'.visFun c (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1))) *
            ((∏ m : D'.M, P'.K (.marg m) (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (xM m)) *
              (∏ s : D'.S,
                P'.K (.sel s) (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (P'.zeroS s))) := by
        intro xFlat
        rw [prod_causalVertex, mul_assoc]
        congr 1
        · exact Finset.prod_congr rfl fun c _ ↦ by
            rw [CausalParam.mkAssign_vis, P'.K_vis_apply]
        · congr 1
          · exact Finset.prod_congr rfl fun m _ ↦ by rw [CausalParam.mkAssign_marg]
          · exact Finset.prod_congr rfl fun s _ ↦ by rw [CausalParam.mkAssign_sel]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul, sum_indEq_coord_prod b y]
    rw [Finset.sum_congr rfl fun xM _ ↦ hVsum xM]
    rw [← eM.symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (xMb : ∀ m : {m // Mb m}, P'.αM m.1) (xMr : ∀ m : {m // ¬ Mb m}, P'.αM m.1),
        indEq y (P'.visFun b (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1)) *
          (∏ m : D'.M, P'.K (.marg m)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1)
            (eM.symm (xMb, xMr) m)) *
          (∏ s : D'.S, P'.K (.sel s)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (P'.zeroS s)) =
        (indEq y (P'.visFun b (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1)) *
          (∏ m : {m // Mb m}, P'.K (.marg m.1)
            (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMb m)) *
          (∏ s : {s // Sb s}, P'.K (.sel s.1)
            (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1) (P'.zeroS s.1))) *
        ((∏ m : {m // ¬ Mb m}, P'.K (.marg m.1)
            (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMr m)) *
          (∏ s : {s // ¬ Sb s}, P'.K (.sel s.1)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xM₀_ref, xMr)) P'.zeroS u.1)
            (P'.zeroS s.1))) := by
      intro xMb xMr
      rw [hvis_eq xSharp hAg xMb xMr]
      have hMp : (∏ m : D'.M, P'.K (.marg m)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1)
            (eM.symm (xMb, xMr) m)) =
          (∏ m : {m // Mb m}, P'.K (.marg m.1)
            (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMb m)) *
          (∏ m : {m // ¬ Mb m}, P'.K (.marg m.1)
            (fun u ↦ (hNoInM u.1 m.1 (Digraph.mem_inNeighborSet_iff.mp u.2)).elim) (xMr m)) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype Mb (fun m ↦ P'.K (.marg m)
          (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (eM.symm (xMb, xMr) m))]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun m _ ↦ ?_)
          (Finset.prod_congr rfl fun m _ ↦ ?_)
        · rw [hmarg_eq, splitSubtypeEquiv_symm_pos Mb P'.αM xMb xMr m.2]
        · rw [hmarg_eq, splitSubtypeEquiv_symm_neg Mb P'.αM xMb xMr m.2]
      have hSp : (∏ s : D'.S, P'.K (.sel s)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (P'.zeroS s)) =
          (∏ s : {s // Sb s}, P'.K (.sel s.1)
            (fun u ↦ P'.mkAssign xSharp₀ (eM.symm (xMb, xMr_ref)) P'.zeroS u.1) (P'.zeroS s.1)) *
          (∏ s : {s // ¬ Sb s}, P'.K (.sel s.1)
            (fun u ↦ P'.mkAssign xSharp (eM.symm (xM₀_ref, xMr)) P'.zeroS u.1) (P'.zeroS s.1)) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype Sb (fun s ↦ P'.K (.sel s)
          (fun u ↦ P'.mkAssign xSharp (eM.symm (xMb, xMr)) P'.zeroS u.1) (P'.zeroS s))]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun s _ ↦ hsel_b_eq xSharp hAg xMb xMr s.1 s.2)
          (Finset.prod_congr rfl fun s _ ↦ hsel_rest_eq xSharp xMb xMr s.1 s.2)
      rw [hMp, hSp]; ring
    refine (Finset.sum_congr rfl fun xMb _ ↦
      Finset.sum_congr rfl fun xMr _ ↦ hsplit xMb xMr).trans ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hSel : ∀ (xSharp : ∀ c, α c) (hAg : ∀ c, c ≠ a → xSharp c = xSharp₀ c),
      smiSelProb P' (pointDist xSharp) = (∑ y : α b, A y) * B xSharp := by
    intro xSharp hAg
    rw [smiSelProb_pointDist]
    have hsum : (∑ xFlat : ∀ c, α c, smiJointWeight P' (pointDist xSharp) xSharp xFlat) =
        ∑ y : α b, ∑ xFlat : ∀ c, α c,
          indEq (xFlat b) y * smiJointWeight P' (pointDist xSharp) xSharp xFlat := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun xFlat _ ↦ by simp_rw [← Finset.sum_mul, indEq_eq_ite]; simp
    rw [hsum]; simp_rw [hFactor xSharp hAg, ← Finset.sum_mul]
  have hS0 := hSel xSharp₀ (fun _ _ ↦ rfl)
  have hS1 := hSel xSharp₁ hAgree
  have hB0 : B xSharp₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hS0; exact hpos₀.ne' hS0
  have hB1 : B xSharp₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hS1; exact hpos₁.ne' hS1
  have hDist : ∀ (xSharp : ∀ c, α c) (hAg : ∀ c, c ≠ a → xSharp c = xSharp₀ c), B xSharp ≠ 0 →
      (∑ xFlat : ∀ c, α c, indEq (xFlat b) yb * smiDist P' (pointDist xSharp) (xSharp, xFlat)) =
        A yb / ∑ y : α b, A y := by
    intro xSharp hAg hB
    simp_rw [smiDist_apply, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul, hFactor xSharp hAg yb, hSel xSharp hAg]
    change A yb * B xSharp * ((∑ y : α b, A y) * B xSharp)⁻¹ = A yb / ∑ y : α b, A y
    rw [← div_eq_mul_inv, mul_div_mul_right _ _ hB]
  rw [hDist xSharp₀ (fun _ _ ↦ rfl) hB0, hDist xSharp₁ hAgree hB1]

/-- If `(slp D).dirGraph` contains a directed edge `a → b` absent from `(slp D').dirGraph`, then
`D'` cannot Observe&Do dominate `D` (`supp_arXiv.tex`, Lemma `le_diff_directed_edge`). -/
theorem not_obsAndDoDominates_of_dirEdge_diff {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)]
    {a b : V} (hab : (slp D).dirGraph.Adj a b) (hnot : ¬ (slp D').dirGraph.Adj a b) :
    ¬ ObsAndDoDominates D D' α := by
  classical
  intro hDom
  let hLift := isLiftable_slp D; let hLift' := isLiftable_slp D'
  have hDomCan := obsAndDoDominates_canDAG_slp hLift hLift' hDom
  obtain ⟨z0, z1, hz01⟩ := exists_pair_ne_pi (α := α)
  obtain ⟨P, hpos₀, hpos₁, hEq1, hEq0⟩ :=
    exists_witness_dirEdge (slp D) hLift hab α z0 z1 hz01
  let Q₀ := pointDist z0
  let xSharp₁ : ∀ c, α c := fun c ↦ if c = a then z1 c else z0 c
  let Q₁ := pointDist xSharp₁
  have hmem₀ : (Q₀, smiDist P Q₀) ∈ smiPairs P :=
    mem_smiPairs_iff.mpr ⟨isProbMass_pointDist z0, hpos₀, rfl⟩
  have hmem₁ : (Q₁, smiDist P Q₁) ∈ smiPairs P :=
    mem_smiPairs_iff.mpr ⟨isProbMass_pointDist xSharp₁, hpos₁, rfl⟩
  obtain ⟨P', _, hPairs⟩ := mem_smiModel_iff.mp ((obsAndDoDominates_iff.mp hDomCan)
    (mem_smiModel_iff.mpr ⟨P, ⟨_, hmem₀⟩, rfl⟩))
  obtain ⟨_, hpos₀', hD₀⟩ := mem_smiPairs_iff.mp (hPairs ▸ hmem₀)
  obtain ⟨_, hpos₁', hD₁⟩ := mem_smiPairs_iff.mp (hPairs ▸ hmem₁)
  have hInv := margin_dirEdge_invariant (slp D') hLift' hnot P' z0 xSharp₁
    (fun c hc ↦ ite_eq_right_iff.mpr fun h ↦ (hc h).elim) hpos₀' hpos₁' (z0 b)
  rw [← hD₀, ← hD₁, hEq1, hEq0] at hInv; exact one_ne_zero hInv

/-- If `(slp D).dirGraph` contains a self-loop `v → v` absent from `(slp D').dirGraph`, then `D'`
cannot Observe&Do dominate `D` (`supp_arXiv.tex`, Lemma `le_diff_self_loop`). -/
theorem not_obsAndDoDominates_of_selfLoop_diff {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)]
    {v : V} (hvv : (slp D).dirGraph.Adj v v) (hnot : ¬ (slp D').dirGraph.Adj v v) :
    ¬ ObsAndDoDominates D D' α :=
  not_obsAndDoDominates_of_dirEdge_diff D D' α hvv hnot

end Papers.arxiv_2509_20433
