module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeroen Gardeyn, Tony Wauters, "A
   goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
   guillotine constraints", arXiv:2508.19306, https://arxiv.org/abs/2508.19306, DOI:
   https://doi.org/10.1016/j.ejor.2021.11.031. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_19306.Ruin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recreate Phase: Insertion Options, Leftover Valuation, and Algorithm 2

Formalization of Section 4.3, Equations (1)–(2), Figure 6, and Algorithm 2 (`alg:recreate`,
`main.tex:313-437`) of `arXiv:2508.19306`. (Equation 3 blinks and footnote 1 linear-time argmin
live in `Papers.arxiv_2508_19306.Blinks`.)

## Main definitions

* `leftoverValue`, `insertionCost`: Polynomial leftover valuation `value(n) = (w · h)^α`
  (Equation 2, `main.tex:393`) and insertion cost `cost(o) = value(n^u_o) - ∑ value(n)`
  (Equation 1, `main.tex:390`).
* `LocalInsertionOption`, `localInsertionOptions`, `insertSubtree`, `createdLeftovers`,
  `PatternNode.insertAt`: Guillotine insertion options and alternating-orientation tree insertion
  (`main.tex:368-375`).
* `RecreateAction`, `RecreateOracle`, `recreateLoop`, `recreate`: Algorithm 2 recreate procedure
  (`main.tex:318-352`).

## Main results

* `leftoverValue_strict_superadditive`, `insertionCost_pos`, `unbalanced_split_lower_cost`:
  For `α > 1`, `value` is strictly superadditive, every insertion has strictly positive cost, and
  among splits with equal total leftover area, the most unbalanced split (preserving a larger
  contiguous leftover rectangle) strictly minimizes insertion cost (`main.tex:397-400`).
* `localInsertionOptions_complete`, `localInsertionOptions_length_rotatable`,
  `localInsertionOptions_length_fixed`: At most 4 insertion options exist for an item in a
  leftover node with 90-degree rotation, and at most 2 without rotation (`main.tex:370-372`).
* `PatternNode.insertAt_valid`, `PatternNode.insertAt_items_perm`,
  `PatternNode.insertAt_leftoverValue_diff`: Tree insertion preserves validity and alternating
  orientations, inserts the item, and decreases total leftover value by exact `insertionCost`
  (`main.tex:379`).
* `figure6_costs` and `figure6_optionC_ne_74`: Exact verification of Figure 6 (`main.tex:402-432`)
  showing option (b) is uniquely optimal (`62 < 76 < 92`) and documenting that option (c) equals
  `12^2 - (8^2 + 2^2) = 76` rather than the caption typo `74` (`main.tex:420`).
* `recreateLoop_steps_eq`, `recreateLoop_invariants`, `recreate_invariants`: Algorithm 2
  preserves validity, keeps total bin area strictly below `A_lim`, and never increases excluded
  item area.
-/

public section

namespace Papers.arxiv_2508_19306

/-! ### Leftover valuation and insertion cost (Equations 1–2, `main.tex:389-400`) -/

/-- Polynomial leftover valuation `value(n) = (width_n · height_n)^α`
(Equation 2, `main.tex:393`). -/
@[expose] public noncomputable def leftoverValue (α : ℝ) (r : Rect) : ℝ :=
  r.area ^ α

/-- Cost `cost(o) = value(n^u_o) - ∑_{n ∈ N^c_o} value(n)` of inserting an item into leftover
`used` producing newly created leftovers `created` (Equation 1, `main.tex:390`). -/
@[expose] public noncomputable def insertionCost (α : ℝ) (used : Rect)
    (created : List Rect) : ℝ :=
  leftoverValue α used - (created.map (leftoverValue α)).sum

public theorem leftoverValue_pos (α : ℝ) (r : Rect) : 0 < leftoverValue α r :=
  Real.rpow_pos_of_pos r.area_pos α

public theorem leftoverValue_nonneg (α : ℝ) (r : Rect) : 0 ≤ leftoverValue α r :=
  le_of_lt (leftoverValue_pos α r)

/-- Scaling all lengths by `c > 0` multiplies `leftoverValue α` by `(c ^ 2) ^ α`. -/
public theorem leftoverValue_scale (α c : ℝ) (hc : 0 < c) (r : Rect) :
    leftoverValue α (r.scale c hc) = (c ^ 2) ^ α * leftoverValue α r := by
  unfold leftoverValue
  rw [Rect.area_scale c hc r, Real.mul_rpow (sq_nonneg c) r.area_nonneg]

/-- Strict superadditivity of `x ↦ x^α` for `α > 1` on positive reals (`main.tex:397-399`):
merging two positive leftover areas strictly increases total leftover value. -/
public theorem leftoverValue_strict_superadditive {α a b : ℝ} (hα : 1 < α)
    (ha : 0 < a) (hb : 0 < b) : a ^ α + b ^ α < (a + b) ^ α := by
  have hab : 0 < a + b := add_pos ha hb
  have hpow : 0 < (a + b) ^ α := Real.rpow_pos_of_pos hab α
  have hx0 : 0 < a / (a + b) := div_pos ha hab
  have hx1 : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have hy0 : 0 < b / (a + b) := div_pos hb hab
  have hy1 : b / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have hxa : (a / (a + b)) ^ α < a / (a + b) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hα
  have hya : (b / (a + b)) ^ α < b / (a + b) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hy0 hy1 hα
  have hsum : (a / (a + b)) ^ α + (b / (a + b)) ^ α < 1 := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self (ne_of_gt hab)]
    linarith
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hab),
    Real.div_rpow (le_of_lt hb) (le_of_lt hab), ← add_div] at hsum
  exact (div_lt_one hpow).mp hsum

private lemma sum_rpow_le_rpow_sum {α : ℝ} (hα : 1 ≤ α) :
    ∀ rs : List Rect, (rs.map (leftoverValue α)).sum ≤ ((rs.map Rect.area).sum) ^ α
  | [] => by
    simp only [List.map_nil, List.sum_nil]
    rw [Real.zero_rpow (by linarith)]
  | r :: rest => by
    have ih := sum_rpow_le_rpow_sum hα rest
    have hrest_nn : 0 ≤ (rest.map Rect.area).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        exact y.area_nonneg
    have hadd := Real.add_rpow_le_rpow_add r.area_nonneg hrest_nn hα
    simp only [List.map_cons, List.sum_cons, leftoverValue] at ih ⊢
    linarith

/-- For `α ≥ 1`, any insertion whose created leftovers have strictly smaller total area than
`used` has strictly positive insertion cost (`main.tex:380, 390`). -/
public theorem insertionCost_pos {α : ℝ} (hα : 1 ≤ α) {used : Rect} {created : List Rect}
    (hlt : (created.map Rect.area).sum < used.area) :
    0 < insertionCost α used created := by
  have hsum_nn : 0 ≤ (created.map Rect.area).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.area_nonneg
  have h1 := sum_rpow_le_rpow_sum hα created
  have h2 : ((created.map Rect.area).sum) ^ α < used.area ^ α :=
    Real.rpow_lt_rpow hsum_nn hlt (by linarith)
  unfold insertionCost
  unfold leftoverValue at h1 ⊢
  linarith

/-- Among pairs of leftover areas with the same sum `a₁ + b₁ = a₂ + b₂`, a strictly more
unbalanced pair (`max a₂ b₂ < max a₁ b₁`) yields strictly greater total leftover value under
`α > 1` (and hence strictly lower insertion cost, `main.tex:397-400`). -/
public theorem unbalanced_split_higher_value {α a₁ b₁ a₂ b₂ : ℝ} (hα : 1 < α)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hsum : a₁ + b₁ = a₂ + b₂) (hmax : max a₂ b₂ < max a₁ b₁) :
    a₂ ^ α + b₂ ^ α < a₁ ^ α + b₁ ^ α := by
  set m₁ := min a₁ b₁
  set M₁ := max a₁ b₁
  set m₂ := min a₂ b₂
  set M₂ := max a₂ b₂
  have hm₁M₁ : m₁ + M₁ = a₁ + b₁ := min_add_max a₁ b₁
  have hm₂M₂ : m₂ + M₂ = a₂ + b₂ := min_add_max a₂ b₂
  have hpow₁ : m₁ ^ α + M₁ ^ α = a₁ ^ α + b₁ ^ α := by
    by_cases h : a₁ ≤ b₁
    · simp only [m₁, M₁, min_eq_left h, max_eq_right h]
    · push Not at h
      simp only [m₁, M₁, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), add_comm]
  have hpow₂ : m₂ ^ α + M₂ ^ α = a₂ ^ α + b₂ ^ α := by
    by_cases h : a₂ ≤ b₂
    · simp only [m₂, M₂, min_eq_left h, max_eq_right h]
    · push Not at h
      simp only [m₂, M₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), add_comm]
  rw [← hpow₁, ← hpow₂]
  have hm₁_nn : 0 ≤ m₁ := le_min ha₁ hb₁
  have hM₁_nn : 0 ≤ M₁ := le_trans ha₁ (le_max_left a₁ b₁)
  have hm₁_lt_m₂ : m₁ < m₂ := by linarith
  have hm₂_le_M₂ : m₂ ≤ M₂ := min_le_max
  have hM₂_lt_M₁ : M₂ < M₁ := hmax
  have hdiff : 0 < M₁ - m₁ := by linarith
  set t := (m₂ - m₁) / (M₁ - m₁)
  have ht0 : 0 < t := div_pos (by linarith) hdiff
  have ht1 : 0 < 1 - t := by
    have : t < 1 := (div_lt_one hdiff).mpr (by linarith)
    linarith
  have hsum_t : (1 - t) + t = 1 := by ring
  have hsum_t' : t + (1 - t) = 1 := by ring
  have hconv := strictConvexOn_rpow hα
  have hne : m₁ ≠ M₁ := ne_of_lt (by linarith)
  have h1 := hconv.2 (Set.mem_Ici.mpr hm₁_nn) (Set.mem_Ici.mpr hM₁_nn) hne ht1 ht0 hsum_t
  have h2 := hconv.2 (Set.mem_Ici.mpr hm₁_nn) (Set.mem_Ici.mpr hM₁_nn) hne ht0 ht1 hsum_t'
  have hm₂_eq : (1 - t) • m₁ + t • M₁ = m₂ := by
    simp only [smul_eq_mul, t]
    field_simp [ne_of_gt hdiff]
    ring
  have hM₂_eq : t • m₁ + (1 - t) • M₁ = M₂ := by
    have hM₂_def : M₂ = m₁ + M₁ - m₂ := by linarith
    rw [hM₂_def]
    simp only [smul_eq_mul, t]
    field_simp [ne_of_gt hdiff]
    ring
  rw [hm₂_eq] at h1
  rw [hM₂_eq] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Corollary for insertion costs: preserving a strictly larger contiguous leftover rectangle
strictly lowers `insertionCost` (`main.tex:397-400`). -/
public theorem unbalanced_split_lower_cost {α : ℝ} (hα : 1 < α) (used r₁ s₁ r₂ s₂ : Rect)
    (hsum : r₁.area + s₁.area = r₂.area + s₂.area)
    (hmax : max r₂.area s₂.area < max r₁.area s₁.area) :
    insertionCost α used [r₁, s₁] < insertionCost α used [r₂, s₂] := by
  have hval := unbalanced_split_higher_value hα r₁.area_nonneg s₁.area_nonneg hsum hmax
  simp only [insertionCost, leftoverValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  linarith

/-! ### Insertion options and guillotine subtree construction (`main.tex:368-375`) -/

/-- Local guillotine insertion choice into a fixed leftover leaf: rotation flag and direction
of the first guillotine cut (`main.tex:369-372`). -/
@[ext]
public structure LocalInsertionOption where
  /-- Whether the item is rotated by 90 degrees before insertion. -/
  rotated : Bool
  /-- Orientation of the first guillotine cut when both width and height have positive slack. -/
  firstCut : CutOrientation
  deriving DecidableEq, Repr

/-- Whether `opt` is a valid insertion option for `item` into `leftover` under `mode`. -/
@[expose] public def LocalInsertionOption.Fits (mode : RotationMode) (item leftover : Rect)
    (opt : LocalInsertionOption) : Prop :=
  (mode = .fixed → opt.rotated = false) ∧ (item.orient opt.rotated).FitsOriented leftover

/-- Exhaustive deduplicated list of local insertion options allowed under `mode`
(`main.tex:370-372`). -/
@[expose] public def localInsertionOptions : RotationMode → List LocalInsertionOption
  | .fixed => [⟨false, .vertical⟩, ⟨false, .horizontal⟩]
  | .rotatable =>
      [⟨false, .vertical⟩, ⟨false, .horizontal⟩, ⟨true, .vertical⟩, ⟨true, .horizontal⟩]

/-- At most 4 insertion options exist with 90-degree rotation (`main.tex:372`). -/
public theorem localInsertionOptions_length_rotatable :
    (localInsertionOptions .rotatable).length = 4 := rfl

/-- At most 2 insertion options exist without rotation (`main.tex:371`). -/
public theorem localInsertionOptions_length_fixed :
    (localInsertionOptions .fixed).length = 2 := rfl

public theorem localInsertionOptions_nodup (mode : RotationMode) :
    (localInsertionOptions mode).Nodup := by
  cases mode <;> decide

/-- Completeness: every feasible `LocalInsertionOption` lies in `localInsertionOptions mode`,
so at most 4 (resp. 2) distinct options exist for any item and leftover node (`main.tex:372`). -/
public theorem localInsertionOptions_complete {mode : RotationMode} {item leftover : Rect}
    {opt : LocalInsertionOption} (h : opt.Fits mode item leftover) :
    opt ∈ localInsertionOptions mode := by
  rcases opt with ⟨rot, fc⟩
  cases mode with
  | fixed =>
    have hrot : rot = false := h.1 rfl
    subst hrot
    cases fc <;> simp [localInsertionOptions]
  | rotatable =>
    cases rot <;> cases fc <;> simp [localInsertionOptions]

/-- Construct the cutting-pattern subtree replacing `leftover` when inserting `item` using `opt`,
together with the exact list of newly created leftover rectangles (`main.tex:369-380`). -/
@[expose] public noncomputable def insertSubtreeAndLeftovers (leftover item : Rect)
    (opt : LocalInsertionOption) : PatternNode × List Rect := by
  classical
  let eff := item.orient opt.rotated
  exact if hw : eff.width < leftover.width then
    if hh : eff.height < leftover.height then
      match opt.firstCut with
      | .vertical =>
          let remH : Rect := ⟨eff.width, leftover.height - eff.height,
            eff.width_pos, sub_pos.mpr hh⟩
          let remW : Rect := ⟨leftover.width - eff.width, leftover.height,
            sub_pos.mpr hw, leftover.height_pos⟩
          let strip : Rect := ⟨eff.width, leftover.height, eff.width_pos, leftover.height_pos⟩
          (.cut .vertical leftover
            [.cut .horizontal strip [.item item opt.rotated, .leftover remH], .leftover remW],
            [remH, remW])
      | .horizontal =>
          let remW : Rect := ⟨leftover.width - eff.width, eff.height,
            sub_pos.mpr hw, eff.height_pos⟩
          let remH : Rect := ⟨leftover.width, leftover.height - eff.height,
            leftover.width_pos, sub_pos.mpr hh⟩
          let strip : Rect := ⟨leftover.width, eff.height, leftover.width_pos, eff.height_pos⟩
          (.cut .horizontal leftover
            [.cut .vertical strip [.item item opt.rotated, .leftover remW], .leftover remH],
            [remW, remH])
    else
      let remW : Rect := ⟨leftover.width - eff.width, leftover.height,
        sub_pos.mpr hw, leftover.height_pos⟩
      (.cut .vertical leftover [.item item opt.rotated, .leftover remW], [remW])
  else
    if hh : eff.height < leftover.height then
      let remH : Rect := ⟨leftover.width, leftover.height - eff.height,
        leftover.width_pos, sub_pos.mpr hh⟩
      (.cut .horizontal leftover [.item item opt.rotated, .leftover remH], [remH])
    else
      (.item item opt.rotated, [])

/-- Subtree generated by inserting `item` into `leftover` under option `opt`. -/
@[expose] public noncomputable def insertSubtree (leftover item : Rect)
    (opt : LocalInsertionOption) : PatternNode :=
  (insertSubtreeAndLeftovers leftover item opt).1

/-- List of leftover rectangles `N^c_o` created by inserting `item` into `leftover` under `opt`
(`main.tex:385`). -/
@[expose] public noncomputable def createdLeftovers (leftover item : Rect)
    (opt : LocalInsertionOption) : List Rect :=
  (insertSubtreeAndLeftovers leftover item opt).2

public theorem insertSubtree_rect (leftover item : Rect) (opt : LocalInsertionOption)
    (hfit : (item.orient opt.rotated).FitsOriented leftover) :
    (insertSubtree leftover item opt).rect = leftover := by
  classical
  unfold insertSubtree insertSubtreeAndLeftovers
  dsimp only
  split_ifs with hw hh hh2
  · cases opt.firstCut <;> rfl
  · rfl
  · rfl
  · have hweq : (item.orient opt.rotated).width = leftover.width :=
      le_antisymm hfit.1 (not_lt.mp hw)
    have hheq : (item.orient opt.rotated).height = leftover.height :=
      le_antisymm hfit.2 (not_lt.mp hh2)
    ext
    · exact hweq
    · exact hheq

public theorem insertSubtree_items (leftover item : Rect) (opt : LocalInsertionOption) :
    (insertSubtree leftover item opt).items = [item] := by
  classical
  unfold insertSubtree insertSubtreeAndLeftovers
  dsimp only
  split_ifs
  · cases opt.firstCut <;> simp
  · simp
  · simp
  · rfl

public theorem insertSubtree_leftovers (leftover item : Rect) (opt : LocalInsertionOption) :
    (insertSubtree leftover item opt).leftovers = createdLeftovers leftover item opt := by
  classical
  unfold insertSubtree createdLeftovers insertSubtreeAndLeftovers
  dsimp only
  split_ifs
  · cases opt.firstCut <;> simp
  · simp
  · simp
  · rfl

public theorem insertSubtree_valid {rotMode : RotationMode} (leftover item : Rect)
    (opt : LocalInsertionOption) (hfit : opt.Fits rotMode item leftover) :
    (insertSubtree leftover item opt).Valid rotMode none := by
  classical
  unfold insertSubtree insertSubtreeAndLeftovers
  dsimp only
  split_ifs with hw hh hh2
  · cases hfc : opt.firstCut
    · refine ⟨fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ?_, ?_⟩
      · refine ⟨⟨fun _ h ↦ by injection h, List.cons_ne_nil _ _, ⟨hfit.1, trivial, trivial⟩,
          ?_, ?_⟩, trivial, trivial⟩
        · simp
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl
      · refine ⟨?_, ?_⟩
        · simp
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl
    · refine ⟨fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ?_, ?_⟩
      · refine ⟨⟨fun _ h ↦ by injection h, List.cons_ne_nil _ _, ⟨hfit.1, trivial, trivial⟩,
          ?_, ?_⟩, trivial, trivial⟩
        · simp
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl
      · refine ⟨?_, ?_⟩
        · simp
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl
  · have hheq : (item.orient opt.rotated).height = leftover.height :=
      le_antisymm hfit.2.2 (not_lt.mp hh)
    refine ⟨fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ⟨hfit.1, trivial, trivial⟩, ?_, ?_⟩
    · simp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hheq
      · rfl
  · have hweq : (item.orient opt.rotated).width = leftover.width :=
      le_antisymm hfit.2.1 (not_lt.mp hw)
    refine ⟨fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ⟨hfit.1, trivial, trivial⟩, ?_, ?_⟩
    · simp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hweq
      · rfl
  · exact hfit.1

/-- When an oriented item matches the leftover rectangle's dimensions exactly, `insertSubtree`
places the item leaf directly with no leftover cuts. -/
public theorem insertSubtree_exact (leftover item : Rect) (opt : LocalInsertionOption)
    (hw : (item.orient opt.rotated).width = leftover.width)
    (hh : (item.orient opt.rotated).height = leftover.height) :
    insertSubtree leftover item opt = .item item opt.rotated := by
  classical
  have hnw : ¬ (item.orient opt.rotated).width < leftover.width := by linarith
  have hnh : ¬ (item.orient opt.rotated).height < leftover.height := by linarith
  simp [insertSubtree, insertSubtreeAndLeftovers, hnw, hnh]

/-- Area conservation for a single insertion: created leftovers plus item equal the consumed
leftover (`main.tex:378-380`). -/
public theorem createdLeftovers_area_sum (leftover item : Rect) (opt : LocalInsertionOption)
    (hfit : (item.orient opt.rotated).FitsOriented leftover) :
    ((createdLeftovers leftover item opt).map Rect.area).sum + item.area = leftover.area := by
  have hv := insertSubtree_valid (rotMode := .rotatable) leftover item opt
    ⟨fun h ↦ by simp at h, hfit⟩
  have hcons := hv.area_conservation
  rw [insertSubtree_items, insertSubtree_leftovers,
    PatternNode.area_of_rect_eq (insertSubtree_rect leftover item opt hfit)] at hcons
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcons
  linarith

/-- Every feasible insertion under `α ≥ 1` has strictly positive insertion cost. -/
public theorem insertionCost_created_pos {α : ℝ} (hα : 1 ≤ α) (leftover item : Rect)
    (opt : LocalInsertionOption) (hfit : (item.orient opt.rotated).FitsOriented leftover) :
    0 < insertionCost α leftover (createdLeftovers leftover item opt) :=
  insertionCost_pos hα
    (by linarith [createdLeftovers_area_sum leftover item opt hfit, item.area_pos])

/-! ### Exact verification of Figure 6 (`fig:proposals`, `main.tex:402-432`) -/

/-- Leftover rectangle `4 × 3` in Figure 6 (`main.tex:429`). -/
@[expose] public def fig6Leftover : Rect := ⟨4, 3, by norm_num, by norm_num⟩

/-- Item rectangle `2 × 1` inserted into `fig6Leftover` in Figure 6 (`main.tex:407-429`). -/
@[expose] public def fig6Item : Rect := ⟨2, 1, by norm_num, by norm_num⟩

private lemma insertionCost_strict_vertical (leftover item : Rect) (rot : Bool)
    (hw : (item.orient rot).width < leftover.width)
    (hh : (item.orient rot).height < leftover.height) :
    insertionCost 2 leftover (createdLeftovers leftover item ⟨rot, .vertical⟩) =
      leftover.area ^ (2 : ℝ) -
        (((item.orient rot).width * (leftover.height - (item.orient rot).height)) ^ (2 : ℝ) +
          ((leftover.width - (item.orient rot).width) * leftover.height) ^ (2 : ℝ)) := by
  classical
  simp only [insertionCost, createdLeftovers, insertSubtreeAndLeftovers, hw, hh, ↓reduceDIte,
    leftoverValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rect.area_mk]

private lemma insertionCost_strict_horizontal (leftover item : Rect) (rot : Bool)
    (hw : (item.orient rot).width < leftover.width)
    (hh : (item.orient rot).height < leftover.height) :
    insertionCost 2 leftover (createdLeftovers leftover item ⟨rot, .horizontal⟩) =
      leftover.area ^ (2 : ℝ) -
        (((leftover.width - (item.orient rot).width) * (item.orient rot).height) ^ (2 : ℝ) +
          (leftover.width * (leftover.height - (item.orient rot).height)) ^ (2 : ℝ)) := by
  classical
  simp only [insertionCost, createdLeftovers, insertSubtreeAndLeftovers, hw, hh, ↓reduceDIte,
    leftoverValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rect.area_mk]

/-- Exact insertion costs for all four options of Figure 6 (`main.tex:402-432`, `α = 2`,
`2BP|R|G`):
- Option (a) (`rotated = false, firstCut = .vertical`): `12^2 - (4^2 + 6^2) = 92`.
- Option (b) (`rotated = true, firstCut = .vertical`): `12^2 - (1^2 + 9^2) = 62` (optimal).
- Option (c) (`rotated = false, firstCut = .horizontal`): `12^2 - (2^2 + 8^2) = 76`.
- Option (d) (`rotated = true, firstCut = .horizontal`): `12^2 - (6^2 + 4^2) = 92`. -/
public theorem figure6_costs :
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨false, .vertical⟩) = 92 ∧
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨true, .vertical⟩) = 62 ∧
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨false, .horizontal⟩) = 76 ∧
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨true, .horizontal⟩) = 92 := by
  have hw0 : (fig6Item.orient false).width < fig6Leftover.width := by
    simp [fig6Item, fig6Leftover]; norm_num
  have hh0 : (fig6Item.orient false).height < fig6Leftover.height := by
    simp [fig6Item, fig6Leftover]
  have hw1 : (fig6Item.orient true).width < fig6Leftover.width := by
    simp [fig6Item, fig6Leftover]
  have hh1 : (fig6Item.orient true).height < fig6Leftover.height := by
    simp [fig6Item, fig6Leftover]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [insertionCost_strict_vertical _ _ _ hw0 hh0]
    simp [fig6Leftover, fig6Item]; norm_num
  · rw [insertionCost_strict_vertical _ _ _ hw1 hh1]
    simp [fig6Leftover, fig6Item]; norm_num
  · rw [insertionCost_strict_horizontal _ _ _ hw0 hh0]
    simp [fig6Leftover, fig6Item]; norm_num
  · rw [insertionCost_strict_horizontal _ _ _ hw1 hh1]
    simp [fig6Leftover, fig6Item]; norm_num

/-- Formalization note on Figure 6(c) (`main.tex:420`):
the compiled caption writes `$cost = 12^2 - (8^2 + 2^2) = 74$`, whereas the exact arithmetic
value is `12^2 - (8^2 + 2^2) = 76 ≠ 74`. Option (b) (`62`) remains uniquely optimal. -/
public theorem figure6_optionC_ne_74 :
    ((12 : ℝ) ^ 2 - (8 ^ 2 + 2 ^ 2) = 76) ∧ ((12 : ℝ) ^ 2 - (8 ^ 2 + 2 ^ 2) ≠ 74) ∧
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨true, .vertical⟩) <
    insertionCost 2 fig6Leftover
      (createdLeftovers fig6Leftover fig6Item ⟨false, .horizontal⟩) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [figure6_costs.2.1, figure6_costs.2.2.1]
  norm_num

/-! ### Alternating-orientation tree insertion (`main.tex:177, 343, 379`) -/

namespace PatternNode

/-- Look up the leftover rectangle at `path` inside cutting-pattern tree `n`, returning `none`
if `path` does not address a leftover leaf. -/
@[expose] public def leftoverAt : NodePath → PatternNode → Option Rect
  | [], .leftover r => some r
  | [], .item _ _ => none
  | [], .cut _ _ _ => none
  | _ :: _, .leftover _ => none
  | _ :: _, .item _ _ => none
  | idx :: rest, .cut _ _ cs =>
      match cs[idx]? with
      | some c => leftoverAt rest c
      | none => none

/-- Splice a valid subtree into a parent cut node of orientation `ori` so that cut orientations
continue to alternate strictly at every tree level (`main.tex:177`). -/
@[expose] public def spliceIntoCut (ori : CutOrientation) : PatternNode → List PatternNode
  | .cut o r cs => if o = ori then cs else [.cut o r cs]
  | n => [n]

@[simp] public theorem spliceIntoCut_item (ori : CutOrientation) (r : Rect) (rot : Bool) :
    spliceIntoCut ori (.item r rot) = [.item r rot] := rfl

public theorem spliceIntoCut_cut_ne {ori o : CutOrientation} (hne : o ≠ ori) (r : Rect)
    (cs : List PatternNode) : spliceIntoCut ori (.cut o r cs) = [.cut o r cs] := by
  simp [spliceIntoCut, hne]

mutual
  /-- Insert `item` into the leftover leaf at `path` using local option `opt`, returning
  `some n'` iff `path` addresses a fitting leftover leaf (`main.tex:343`). -/
  @[expose] public noncomputable def insertAt (item : Rect) (opt : LocalInsertionOption) :
      NodePath → PatternNode → Option PatternNode
    | [], .leftover l => by
        classical
        exact if (item.orient opt.rotated).FitsOriented l then
          some (insertSubtree l item opt)
        else none
    | [], .item _ _ => none
    | [], .cut _ _ _ => none
    | _ :: _, .leftover _ => none
    | _ :: _, .item _ _ => none
    | idx :: rest, .cut ori r cs =>
        (insertAtList item opt ori idx rest cs).map (PatternNode.cut ori r)

  /-- Helper inserting into child `idx` of a cut node of orientation `ori`, splicing if needed. -/
  @[expose] public noncomputable def insertAtList (item : Rect) (opt : LocalInsertionOption)
      (ori : CutOrientation) : ℕ → NodePath → List PatternNode → Option (List PatternNode)
    | _, _, [] => none
    | 0, rest, c :: cs =>
        (insertAt item opt rest c).map fun c' ↦ spliceIntoCut ori c' ++ cs
    | idx + 1, rest, c :: cs =>
        (insertAtList item opt ori idx rest cs).map (c :: ·)
end

public theorem insertAt_leftover_exact (r item : Rect) (opt : LocalInsertionOption)
    (hw : (item.orient opt.rotated).width = r.width)
    (hh : (item.orient opt.rotated).height = r.height) :
    (PatternNode.leftover r).insertAt item opt [] = some (.item item opt.rotated) := by
  classical
  have hfit : (item.orient opt.rotated).FitsOriented r := ⟨le_of_eq hw, le_of_eq hh⟩
  simp [insertAt, hfit, insertSubtree_exact r item opt hw hh]

private lemma spliceIntoCut_ne_nil {rotMode : RotationMode} {ori : CutOrientation}
    {sub : PatternNode} (hv : sub.Valid rotMode none) :
    spliceIntoCut ori sub ≠ [] := by
  cases sub with
  | item _ _ => exact List.cons_ne_nil _ _
  | leftover _ => exact List.cons_ne_nil _ _
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs
    · exact hv.2.1
    · exact List.cons_ne_nil _ _

private lemma spliceIntoCut_validList {rotMode : RotationMode} {ori : CutOrientation}
    {sub : PatternNode} (hv : sub.Valid rotMode none) :
    ValidList rotMode (some ori.flip) (spliceIntoCut ori sub) := by
  cases sub with
  | item _ _ => exact ⟨hv, trivial⟩
  | leftover _ => exact ⟨trivial, trivial⟩
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs with heq
    · subst heq
      exact hv.2.2.1
    · have hflip : o = ori.flip := by
        cases o <;> cases ori <;> simp_all
      refine ⟨⟨fun x hx ↦ by cases hx; exact hflip, hv.2.1, hv.2.2.1, hv.2.2.2⟩, trivial⟩

private lemma spliceIntoCut_items (ori : CutOrientation) (sub : PatternNode) :
    (spliceIntoCut ori sub).flatMap PatternNode.items = sub.items := by
  cases sub with
  | item _ _ => simp [spliceIntoCut]
  | leftover _ => simp [spliceIntoCut]
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs <;> simp

private lemma spliceIntoCut_leftovers (ori : CutOrientation) (sub : PatternNode) :
    (spliceIntoCut ori sub).flatMap PatternNode.leftovers = sub.leftovers := by
  cases sub with
  | item _ _ => simp [spliceIntoCut]
  | leftover _ => simp [spliceIntoCut]
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs <;> simp

private lemma spliceIntoCut_dims_vertical {rotMode : RotationMode} {sub : PatternNode}
    (hv : sub.Valid rotMode none) :
    ((spliceIntoCut .vertical sub).map PatternNode.width).sum = sub.width ∧
    ∀ c ∈ spliceIntoCut .vertical sub, c.height = sub.height := by
  cases sub with
  | item _ _ => simp [spliceIntoCut]
  | leftover _ => simp [spliceIntoCut]
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs with heq
    · subst heq
      exact hv.2.2.2
    · simp

private lemma spliceIntoCut_dims_horizontal {rotMode : RotationMode} {sub : PatternNode}
    (hv : sub.Valid rotMode none) :
    ((spliceIntoCut .horizontal sub).map PatternNode.height).sum = sub.height ∧
    ∀ c ∈ spliceIntoCut .horizontal sub, c.width = sub.width := by
  cases sub with
  | item _ _ => simp [spliceIntoCut]
  | leftover _ => simp [spliceIntoCut]
  | cut o r cs =>
    simp only [spliceIntoCut]
    split_ifs with heq
    · subst heq
      exact hv.2.2.2
    · simp

private lemma validList_append {rotMode : RotationMode} {eo : Option CutOrientation}
    {l₁ l₂ : List PatternNode} (h₁ : ValidList rotMode eo l₁) (h₂ : ValidList rotMode eo l₂) :
    ValidList rotMode eo (l₁ ++ l₂) := by
  rw [validList_iff] at h₁ h₂ ⊢
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

/-- Tree insertion preserves enclosing rectangle dimensions. -/
public theorem insertAt_rect {item : Rect} {opt : LocalInsertionOption}
    {path : NodePath} {n n' : PatternNode}
    (h : n.insertAt item opt path = some n') : n'.rect = n.rect := by
  cases n with
  | item _ _ => cases path <;> simp [insertAt] at h
  | leftover l =>
    cases path with
    | nil =>
      classical
      simp only [insertAt] at h
      split_ifs at h with hfit
      cases h
      exact insertSubtree_rect l item opt hfit
    | cons _ _ => simp [insertAt] at h
  | cut ori r cs =>
    cases path with
    | nil => simp [insertAt] at h
    | cons idx rest =>
      simp only [insertAt, Option.map_eq_some_iff] at h
      rcases h with ⟨cs', _, rfl⟩
      rfl

/-- Tree insertion preserves structural validity and strict alternating cut orientations
(`main.tex:177, 180, 343`). -/
public theorem insertAt_valid {rotMode : RotationMode} {eo : Option CutOrientation}
    {item : Rect} {opt : LocalInsertionOption} (hrot : rotMode = .fixed → opt.rotated = false)
    {path : NodePath} {n n' : PatternNode}
    (hv : n.Valid rotMode eo) (hins : n.insertAt item opt path = some n') :
    n'.Valid rotMode none := by
  refine hv.recOn (motive := fun _ t ↦
    ∀ p t', t.insertAt item opt p = some t' → t'.Valid rotMode none) ?_ ?_ ?_ path n' hins
  · intro _ _ _ _ p _ h
    cases p <;> simp [insertAt] at h
  · intro _ l p t' h
    cases p with
    | nil =>
      classical
      simp only [insertAt] at h
      split_ifs at h with hfit
      cases h
      exact insertSubtree_valid l item opt ⟨hrot, hfit⟩
    | cons _ _ => simp [insertAt] at h
  · intro _ ori r cs _ _ hch hdims ih p t' h
    cases p with
    | nil => simp [insertAt] at h
    | cons idx rest =>
      simp only [insertAt, Option.map_eq_some_iff] at h
      rcases h with ⟨cs', hcs', rfl⟩
      have hlist : ∀ (ls : List PatternNode) (k : ℕ) (ls' : List PatternNode),
          (∀ c ∈ ls, c.Valid rotMode (some ori.flip)) →
          (∀ c ∈ ls, ∀ c', c.insertAt item opt rest = some c' → c'.Valid rotMode none) →
          insertAtList item opt ori k rest ls = some ls' →
          ls' ≠ [] ∧ ValidList rotMode (some ori.flip) ls' ∧
          (match ori with
            | .vertical =>
                (ls'.map PatternNode.width).sum = (ls.map PatternNode.width).sum ∧
                ((∀ c ∈ ls, c.height = r.height) → ∀ c ∈ ls', c.height = r.height)
            | .horizontal =>
                (ls'.map PatternNode.height).sum = (ls.map PatternNode.height).sum ∧
                ((∀ c ∈ ls, c.width = r.width) → ∀ c ∈ ls', c.width = r.width)) := by
        intro ls k ls' hlv hli hsome
        induction ls generalizing k ls' with
        | nil => cases k <;> simp [insertAtList] at hsome
        | cons a as ihas =>
          cases k with
          | zero =>
            simp only [insertAtList, Option.map_eq_some_iff] at hsome
            rcases hsome with ⟨a', ha', rfl⟩
            have ha'v : a'.Valid rotMode none := hli a (List.mem_cons_self ..) a' ha'
            have ha'rect : a'.rect = a.rect := insertAt_rect ha'
            refine ⟨List.append_ne_nil_of_left_ne_nil (spliceIntoCut_ne_nil ha'v) as,
              validList_append (spliceIntoCut_validList ha'v)
                ((validList_iff ..).mpr fun x hx ↦ hlv x (List.mem_cons_of_mem _ hx)), ?_⟩
            cases ori with
            | vertical =>
              have hsd := spliceIntoCut_dims_vertical ha'v
              have hw_eq : a'.width = a.width := PatternNode.width_eq_of_rect_eq ha'rect
              have hh_eq : a'.height = a.height := PatternNode.height_eq_of_rect_eq ha'rect
              refine ⟨?_, ?_⟩
              · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                  hsd.1, hw_eq]
              · intro hh x hx
                rcases List.mem_append.mp hx with h1 | h2
                · rw [hsd.2 x h1, hh_eq]
                  exact hh a (List.mem_cons_self ..)
                · exact hh x (List.mem_cons_of_mem _ h2)
            | horizontal =>
              have hsd := spliceIntoCut_dims_horizontal ha'v
              have hw_eq : a'.width = a.width := PatternNode.width_eq_of_rect_eq ha'rect
              have hh_eq : a'.height = a.height := PatternNode.height_eq_of_rect_eq ha'rect
              refine ⟨?_, ?_⟩
              · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                  hsd.1, hh_eq]
              · intro hw x hx
                rcases List.mem_append.mp hx with h1 | h2
                · rw [hsd.2 x h1, hw_eq]
                  exact hw a (List.mem_cons_self ..)
                · exact hw x (List.mem_cons_of_mem _ h2)
          | succ m =>
            simp only [insertAtList, Option.map_eq_some_iff] at hsome
            rcases hsome with ⟨as', has', rfl⟩
            have hrec := ihas m as' (fun x hx ↦ hlv x (List.mem_cons_of_mem _ hx))
              (fun x hx ↦ hli x (List.mem_cons_of_mem _ hx)) has'
            refine ⟨List.cons_ne_nil _ _, ⟨hlv a (List.mem_cons_self ..), hrec.2.1⟩, ?_⟩
            cases ori with
            | vertical =>
              refine ⟨by simp [List.map_cons, List.sum_cons, hrec.2.2.1], ?_⟩
              intro hh x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hh x (List.mem_cons_self ..)
              · exact hrec.2.2.2 (fun y hy ↦ hh y (List.mem_cons_of_mem _ hy)) x hmem
            | horizontal =>
              refine ⟨by simp [List.map_cons, List.sum_cons, hrec.2.2.1], ?_⟩
              intro hw x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hw x (List.mem_cons_self ..)
              · exact hrec.2.2.2 (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)) x hmem
      have hres := hlist cs idx cs' hch (fun c hc ↦ ih c hc rest) hcs'
      refine ⟨fun _ h ↦ by simp at h, hres.1, hres.2.1, ?_⟩
      cases ori with
      | vertical =>
        exact ⟨hres.2.2.1.trans hdims.1, hres.2.2.2 hdims.2⟩
      | horizontal =>
        exact ⟨hres.2.2.1.trans hdims.1, hres.2.2.2 hdims.2⟩

/-- Tree insertion adds exactly `item` to the pattern's item multiset (`main.tex:343-345`). -/
public theorem insertAt_items_perm {item : Rect} {opt : LocalInsertionOption}
    {path : NodePath} {n n' : PatternNode}
    (h : n.insertAt item opt path = some n') :
    n'.items.Perm (item :: n.items) := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ p t', t.insertAt item opt p = some t' →
      t'.items.Perm (item :: t.items))
    (motive_2 := fun ls ↦ ∀ ori idx p ls',
      insertAtList item opt ori idx p ls = some ls' →
      (ls'.flatMap PatternNode.items).Perm (item :: ls.flatMap PatternNode.items))
    (fun _ _ p _ h ↦ by cases p <;> simp [insertAt] at h)
    (fun l p t' h ↦ by
      cases p with
      | nil =>
        classical
        simp only [insertAt] at h
        split_ifs at h with hfit
        cases h
        rw [insertSubtree_items]
        exact List.Perm.refl _
      | cons _ _ => simp [insertAt] at h)
    (fun ori r cs ih p t' h ↦ by
      cases p with
      | nil => simp [insertAt] at h
      | cons idx rest =>
        simp only [insertAt, Option.map_eq_some_iff] at h
        rcases h with ⟨cs', hcs', rfl⟩
        simpa only [items_cut] using ih ori idx rest cs' hcs')
    (fun _ idx _ _ h ↦ by cases idx <;> simp [insertAtList] at h)
    (fun c cs ihc ihcs ori idx p ls' h ↦ by
      cases idx with
      | zero =>
        simp only [insertAtList, Option.map_eq_some_iff] at h
        rcases h with ⟨c', hc', rfl⟩
        simp only [List.flatMap_append, spliceIntoCut_items, List.flatMap_cons]
        exact List.Perm.append_right _ (ihc p c' hc')
      | succ k =>
        simp only [insertAtList, Option.map_eq_some_iff] at h
        rcases h with ⟨cs', hcs', rfl⟩
        simp only [List.flatMap_cons]
        have h1 := List.Perm.append_left c.items (ihcs ori k p cs' hcs')
        have h2 : (c.items ++ item :: cs.flatMap items).Perm
            (item :: (c.items ++ cs.flatMap items)) :=
          List.perm_middle
        exact h1.trans h2)
    n path n' h

/-- Total leftover value `∑_{l ∈ leftovers n} value(l)` of a single cutting-pattern tree. -/
@[expose] public noncomputable def leftoverValueSum (α : ℝ) (n : PatternNode) : ℝ :=
  (n.leftovers.map (leftoverValue α)).sum

/-- Equation (1) (`main.tex:379, 390`) verified at tree level:
inserting `item` into the leftover leaf `l` at `path` reduces the tree's total leftover value
by exactly `insertionCost α l (createdLeftovers l item opt)`. -/
public theorem insertAt_leftoverValue_diff (α : ℝ) {item : Rect} {opt : LocalInsertionOption}
    {path : NodePath} {n n' : PatternNode}
    (h : n.insertAt item opt path = some n') :
    ∃ (l : Rect),
      (item.orient opt.rotated).FitsOriented l ∧
      n.leftoverAt path = some l ∧
      n.leftoverValueSum α - n'.leftoverValueSum α =
        insertionCost α l (createdLeftovers l item opt) := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ p t', t.insertAt item opt p = some t' →
      ∃ (l : Rect),
        (item.orient opt.rotated).FitsOriented l ∧
        t.leftoverAt p = some l ∧
        t.leftoverValueSum α - t'.leftoverValueSum α =
          insertionCost α l (createdLeftovers l item opt))
    (motive_2 := fun ls ↦ ∀ ori idx p ls',
      insertAtList item opt ori idx p ls = some ls' →
      ∃ (c : PatternNode) (l : Rect),
        (item.orient opt.rotated).FitsOriented l ∧
        ls[idx]? = some c ∧ c.leftoverAt p = some l ∧
        ((ls.flatMap leftovers).map (leftoverValue α)).sum -
          ((ls'.flatMap leftovers).map (leftoverValue α)).sum =
          insertionCost α l (createdLeftovers l item opt))
    (fun _ _ p _ h ↦ by cases p <;> simp [insertAt] at h)
    (fun l p t' h ↦ by
      cases p with
      | nil =>
        classical
        simp only [insertAt] at h
        split_ifs at h with hfit
        cases h
        refine ⟨l, hfit, rfl, ?_⟩
        simp [leftoverValueSum, insertSubtree_leftovers, insertionCost]
      | cons _ _ => simp [insertAt] at h)
    (fun ori r cs ih p t' h ↦ by
      cases p with
      | nil => simp [insertAt] at h
      | cons idx rest =>
        simp only [insertAt, Option.map_eq_some_iff] at h
        rcases h with ⟨cs', hcs', rfl⟩
        rcases ih ori idx rest cs' hcs' with ⟨c, l, hfit, hget, hlat, hdiff⟩
        refine ⟨l, hfit, ?_, ?_⟩
        · simp [leftoverAt, hget, hlat]
        · simpa [leftoverValueSum, leftovers_cut] using hdiff)
    (fun _ idx _ _ h ↦ by cases idx <;> simp [insertAtList] at h)
    (fun c cs ihc ihcs ori idx p ls' h ↦ by
      cases idx with
      | zero =>
        simp only [insertAtList, Option.map_eq_some_iff] at h
        rcases h with ⟨c', hc', rfl⟩
        rcases ihc p c' hc' with ⟨l, hfit, hlat, hdiff⟩
        refine ⟨c, l, hfit, rfl, hlat, ?_⟩
        simp only [List.flatMap_append, spliceIntoCut_leftovers, List.flatMap_cons,
          List.map_append, List.sum_append]
        unfold leftoverValueSum at hdiff
        linarith
      | succ k =>
        simp only [insertAtList, Option.map_eq_some_iff] at h
        rcases h with ⟨cs', hcs', rfl⟩
        rcases ihcs ori k p cs' hcs' with ⟨d, l, hfit, hget, hlat, hdiff⟩
        refine ⟨d, l, hfit, hget, hlat, ?_⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append]
        linarith)
    n path n' h

end PatternNode

/-! ### Algorithm 2 (`alg:recreate`, `main.tex:318-352`) -/

/-- Update cutting pattern at index `patIdx` by inserting `item` at `path` using `opt`. -/
@[expose] public noncomputable def insertIntoPatterns (item : Rect) (opt : LocalInsertionOption) :
    ℕ → NodePath → List CuttingPattern → Option (List CuttingPattern)
  | _, _, [] => none
  | 0, path, c :: rest =>
      (c.root.insertAt item opt path).map fun root' ↦ ⟨c.bin, root'⟩ :: rest
  | idx + 1, path, c :: rest =>
      (insertIntoPatterns item opt idx path rest).map (c :: ·)

public theorem insertIntoPatterns_zero (item : Rect) (opt : LocalInsertionOption)
    (path : NodePath) (c : CuttingPattern) (rest : List CuttingPattern) :
    insertIntoPatterns item opt 0 path (c :: rest) =
      (c.root.insertAt item opt path).map fun root' ↦ ⟨c.bin, root'⟩ :: rest := rfl

/-- Possible action chosen by Algorithm 2 (lines 5-18, `main.tex:330-346`) for a candidate
excluded item `e`: insert into an existing pattern, open a new bin within `aLim` and insert,
or leave `e` excluded. -/
public inductive RecreateAction where
  /-- Insert into existing cutting pattern `patIdx` at leftover `path` with `opt`. -/
  | insertExisting (patIdx : ℕ) (path : NodePath) (opt : LocalInsertionOption)
  /-- Open a new bin `bin` (with `bin.area < Δ`) and insert `e` at its root using `opt`. -/
  | openNewBin (bin : Rect) (opt : LocalInsertionOption)
  /-- Leave the item excluded if no feasible insertion or eligible new bin is available. -/
  | skip

/-- Validity of a `RecreateAction` for candidate item `e` in state `s` under `inst` and `aLim`. -/
@[expose] public def RecreateAction.Valid (inst : Instance) (aLim : WithTop ℝ)
    (s : Solution) (e : Rect) : RecreateAction → Prop
  | .insertExisting patIdx path opt =>
      (inst.variant.rotMode = .fixed → opt.rotated = false) ∧
      ∃ ps', insertIntoPatterns e opt patIdx path s.patterns = some ps'
  | .openNewBin bin opt =>
      bin ∈ inst.binTypes ∧
      ((s.totalBinArea + bin.area : ℝ) : WithTop ℝ) < aLim ∧
      opt.Fits inst.variant.rotMode e bin
  | .skip => True

/-- Remove the first occurrence of item `e` from a list of rectangles (using classical equality). -/
@[expose] public noncomputable def eraseFirstRect (e : Rect) : List Rect → List Rect
  | [] => []
  | r :: rs => by
      classical
      exact if r = e then rs else r :: eraseFirstRect e rs

private lemma eraseFirstRect_perm {e : Rect} :
    ∀ {l : List Rect}, e ∈ l → (e :: eraseFirstRect e l).Perm l
  | [], h => by simp at h
  | r :: rs, h => by
    classical
    simp only [eraseFirstRect]
    by_cases hre : r = e
    · subst hre
      simp only [↓reduceIte]
      exact List.Perm.refl _
    · simp only [hre, ↓reduceIte]
      have hm : e ∈ rs := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hre
        · exact hmem
      have ih := eraseFirstRect_perm hm
      exact (List.Perm.swap r e _).trans (ih.cons r)

private lemma eraseFirstRect_sublist (e : Rect) :
    ∀ l : List Rect, (eraseFirstRect e l).Sublist l
  | [] => List.Sublist.slnil
  | r :: rs => by
    classical
    simp only [eraseFirstRect]
    split_ifs
    · exact List.sublist_cons_self r rs
    · exact (eraseFirstRect_sublist e rs).cons_cons r

/-- Execute one recreate step for candidate item `e ∈ s.excluded` under a valid action. -/
@[expose] public noncomputable def recreateApply (s : Solution) (e : Rect) :
    RecreateAction → Solution
  | .insertExisting patIdx path opt =>
      match insertIntoPatterns e opt patIdx path s.patterns with
      | some ps' => ⟨ps', eraseFirstRect e s.excluded⟩
      | none => s
  | .openNewBin bin opt => by
      classical
      exact if (e.orient opt.rotated).FitsOriented bin then
        ⟨⟨bin, insertSubtree bin e opt⟩ :: s.patterns, eraseFirstRect e s.excluded⟩
      else s
  | .skip => s

public theorem eraseFirstRect_singleton (e : Rect) : eraseFirstRect e [e] = [] := by
  classical
  simp [eraseFirstRect]

public theorem recreateApply_insertExisting_some {s : Solution} {e : Rect} {patIdx : ℕ}
    {path : NodePath} {opt : LocalInsertionOption} {ps' : List CuttingPattern}
    (h : insertIntoPatterns e opt patIdx path s.patterns = some ps') :
    recreateApply s e (.insertExisting patIdx path opt) = ⟨ps', eraseFirstRect e s.excluded⟩ := by
  simp [recreateApply, h]

private lemma insertIntoPatterns_props {inst : Instance} {e : Rect} {opt : LocalInsertionOption}
    (hrot : inst.variant.rotMode = .fixed → opt.rotated = false) :
    ∀ {patIdx : ℕ} {path : NodePath} {cs cs' : List CuttingPattern},
      (∀ c ∈ cs, c.bin ∈ inst.binTypes) →
      (∀ c ∈ cs, c.Valid inst.variant.rotMode) →
      (∀ c ∈ cs, c.items ≠ []) →
      insertIntoPatterns e opt patIdx path cs = some cs' →
      (∀ c ∈ cs', c.bin ∈ inst.binTypes) ∧
      (∀ c ∈ cs', c.Valid inst.variant.rotMode) ∧
      (∀ c ∈ cs', c.items ≠ []) ∧
      (cs'.map fun c ↦ c.bin.area).sum = (cs.map fun c ↦ c.bin.area).sum ∧
      (cs'.flatMap CuttingPattern.items).Perm (e :: cs.flatMap CuttingPattern.items)
  | _, _, [], _, _, _, _, h => by simp [insertIntoPatterns] at h
  | 0, path, c :: rest, cs', hall, hval, hne, h => by
    simp only [insertIntoPatterns, Option.map_eq_some_iff] at h
    rcases h with ⟨root', hroot', rfl⟩
    have hcval := hval c (List.mem_cons_self ..)
    have hrect := PatternNode.insertAt_rect hroot'
    have hvalid' : (⟨c.bin, root'⟩ : CuttingPattern).Valid inst.variant.rotMode :=
      ⟨hrect.trans hcval.1, PatternNode.insertAt_valid hrot hcval.2 hroot'⟩
    have hitems' := PatternNode.insertAt_items_perm hroot'
    refine ⟨?_, ?_, ?_, by simp, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hall c (List.mem_cons_self ..)
      · exact hall x (List.mem_cons_of_mem _ hm)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hvalid'
      · exact hval x (List.mem_cons_of_mem _ hm)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · intro hemp
        have hlen := hitems'.length_eq
        simp only [CuttingPattern.items_mk] at hemp
        rw [hemp] at hlen
        simp at hlen
      · exact hne x (List.mem_cons_of_mem _ hm)
    · simp only [List.flatMap_cons, CuttingPattern.items_mk]
      exact List.Perm.append_right _ hitems'
  | k + 1, path, c :: rest, cs', hall, hval, hne, h => by
    simp only [insertIntoPatterns, Option.map_eq_some_iff] at h
    rcases h with ⟨rest', hrest', rfl⟩
    have ih := insertIntoPatterns_props hrot
      (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hval x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hrest'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hall x (List.mem_cons_self ..)
      · exact ih.1 x hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hval x (List.mem_cons_self ..)
      · exact ih.2.1 x hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hne x (List.mem_cons_self ..)
      · exact ih.2.2.1 x hm
    · simp only [List.map_cons, List.sum_cons, ih.2.2.2.1]
    · simp only [List.flatMap_cons]
      have h1 := List.Perm.append_left c.items ih.2.2.2.2
      exact h1.trans List.perm_middle

/-- A valid recreate step preserves `ValidFor`, `AllNonEmpty`, strict bin-area bound `< aLim`,
and only removes items from `excluded`. -/
public theorem recreateApply_invariants {inst : Instance} {aLim : WithTop ℝ} {s : Solution}
    {e : Rect} {act : RecreateAction}
    (hv : s.ValidFor inst) (hne : s.AllNonEmpty) (he : e ∈ s.excluded)
    (harea : (s.totalBinArea : WithTop ℝ) < aLim)
    (hact : act.Valid inst aLim s e) :
    (recreateApply s e act).ValidFor inst ∧
    (recreateApply s e act).AllNonEmpty ∧
    ((recreateApply s e act).totalBinArea : WithTop ℝ) < aLim ∧
    (recreateApply s e act).excluded.Sublist s.excluded := by
  cases act with
  | skip =>
    exact ⟨hv, hne, harea, List.Sublist.refl _⟩
  | insertExisting patIdx path opt =>
    rcases hact with ⟨hrot, ps', hps'⟩
    have hp := insertIntoPatterns_props hrot hv.bins_allowed hv.patterns_valid hne hps'
    simp only [recreateApply, hps']
    refine ⟨⟨hp.1, hp.2.1, ?_⟩, hp.2.2.1, ?_, eraseFirstRect_sublist e s.excluded⟩
    · have h1 := List.Perm.append_right (eraseFirstRect e s.excluded) hp.2.2.2.2
      have h2 : (e :: s.patterns.flatMap CuttingPattern.items ++
          eraseFirstRect e s.excluded).Perm
          (s.patterns.flatMap CuttingPattern.items ++ (e :: eraseFirstRect e s.excluded)) :=
        List.perm_middle.symm
      have h3 := List.Perm.append_left (s.patterns.flatMap CuttingPattern.items)
        (eraseFirstRect_perm he)
      exact (h1.trans (h2.trans h3)).trans hv.items_perm
    · have htot : (⟨ps', eraseFirstRect e s.excluded⟩ : Solution).totalBinArea = s.totalBinArea :=
        by rw [Solution.totalBinArea_mk, hp.2.2.2.1]; rfl
      rw [htot]
      exact harea
  | openNewBin bin opt =>
    rcases hact with ⟨hbin, hlim, hfit⟩
    classical
    simp only [recreateApply, hfit.2, ↓reduceIte]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, eraseFirstRect_sublist e s.excluded⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact hbin
      · exact hv.bins_allowed c hm
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact ⟨insertSubtree_rect bin e opt hfit.2, insertSubtree_valid bin e opt hfit⟩
      · exact hv.patterns_valid c hm
    · simp only [List.flatMap_cons, CuttingPattern.items_mk, insertSubtree_items,
        List.singleton_append]
      have hmid : ((e :: s.patterns.flatMap CuttingPattern.items) ++
          eraseFirstRect e s.excluded).Perm
          (s.patterns.flatMap CuttingPattern.items ++ (e :: eraseFirstRect e s.excluded)) :=
        List.perm_middle.symm
      have her := List.Perm.append_left (s.patterns.flatMap CuttingPattern.items)
        (eraseFirstRect_perm he)
      exact (hmid.trans her).trans hv.items_perm
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · simp [CuttingPattern.items_mk, insertSubtree_items]
      · exact hne c hm
    · rw [Solution.totalBinArea_cons, add_comm]
      exact hlim

/-- Abstract selection oracle for Algorithm 2 (`alg:recreate`, `main.tex:330-346`):
given the current state `s` and the nonempty list `remaining` (`\tilde{E}`) of items not yet
attempted, selects an index into `remaining` (e.g. a most-restricted item) and a valid
recreate action (e.g. chosen via blinking). -/
public structure RecreateOracle (inst : Instance) (aLim : WithTop ℝ) where
  /-- Chooses an index in `remaining` for the next candidate item `e_mr`. -/
  pickItem : Solution → List Rect → ℕ
  /-- The picked index is in bounds whenever `remaining` is nonempty. -/
  pickItem_lt : ∀ s rem, rem ≠ [] → pickItem s rem < rem.length
  /-- Chooses a recreate action for the selected item `e`. -/
  chooseAction : Solution → Rect → RecreateAction
  /-- The chosen action satisfies Algorithm 2's feasibility and bin-area constraints. -/
  chooseAction_valid : ∀ s e, (chooseAction s e).Valid inst aLim s e

/-- Canonical trivial inhabitant of `RecreateOracle` (skips every item). -/
public def RecreateOracle.skipAll (inst : Instance) (aLim : WithTop ℝ) :
    RecreateOracle inst aLim where
  pickItem _ _ := 0
  pickItem_lt _ _ hne := List.length_pos_of_ne_nil hne
  chooseAction _ _ := .skip
  chooseAction_valid _ _ := trivial

private def eraseIdxList {α : Type*} : ℕ → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: eraseIdxList k xs

private lemma eraseIdxList_length {α : Type*} :
    ∀ (k : ℕ) (l : List α), k < l.length → (eraseIdxList k l).length + 1 = l.length
  | _, [], h => by simp at h
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: xs, h => by
    simp only [eraseIdxList, List.length_cons] at h ⊢
    have ih := eraseIdxList_length k xs (by omega)
    omega

private lemma eraseIdxList_sublist {α : Type*} :
    ∀ (k : ℕ) (l : List α), (eraseIdxList k l).Sublist l
  | k, [] => by cases k <;> exact List.Sublist.slnil
  | 0, x :: xs => List.sublist_cons_self x xs
  | k + 1, x :: xs => (eraseIdxList_sublist k xs).cons_cons x

private lemma eraseIdxList_perm {α : Type*} :
    ∀ {k : ℕ} {l : List α} (hk : k < l.length), (l[k]'hk :: eraseIdxList k l).Perm l
  | _, [], h => by simp at h
  | 0, _ :: _, _ => List.Perm.refl _
  | k + 1, x :: xs, h => by
    simp only [List.getElem_cons_succ, eraseIdxList]
    exact (List.Perm.swap x _ _).trans ((eraseIdxList_perm (by simp at h; omega)).cons x)

private lemma subperm_of_cons_subperm_cons {α : Type*} {a : α} {l₁ l₂ : List α}
    (h : (a :: l₁).Subperm (a :: l₂)) : l₁.Subperm l₂ := by
  classical
  rw [List.subperm_iff_count] at h ⊢
  intro x
  have hx := h x
  simp only [List.count_cons] at hx
  omega

private lemma subperm_eraseFirstRect_of_eraseIdx {k : ℕ} {rem ex : List Rect}
    (hk : k < rem.length) (hsub : rem.Subperm ex) :
    (eraseIdxList k rem).Subperm (eraseFirstRect (rem[k]'hk) ex) := by
  have he : rem[k]'hk ∈ ex := hsub.subset (List.getElem_mem hk)
  have h1 : (rem[k]'hk :: eraseIdxList k rem).Subperm ex :=
    (eraseIdxList_perm hk).subperm.trans hsub
  have h2 : (rem[k]'hk :: eraseIdxList k rem).Subperm
      (rem[k]'hk :: eraseFirstRect (rem[k]'hk) ex) :=
    h1.trans (eraseFirstRect_perm he).symm.subperm
  exact subperm_of_cons_subperm_cons h2

/-- Recursive loop of Algorithm 2 (`alg:recreate`, lines 4-19, `main.tex:329-348`),
returning both the recreated solution and the exact number of iterations executed. -/
public noncomputable def recreateLoop {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) :
    (rem : List Rect) → Solution → Solution × ℕ
  | [], s => (s, 0)
  | r :: rs, s =>
      have hk : oracle.pickItem s (r :: rs) < (r :: rs).length :=
        oracle.pickItem_lt s (r :: rs) (List.cons_ne_nil _ _)
      have hdec : (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)).length <
          (r :: rs).length := by
        have hlen := eraseIdxList_length (oracle.pickItem s (r :: rs)) (r :: rs) hk
        omega
      let e := (r :: rs)[oracle.pickItem s (r :: rs)]'hk
      let s' := recreateApply s e (oracle.chooseAction s e)
      let res := recreateLoop oracle (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)) s'
      (res.1, res.2 + 1)
termination_by rem _ => rem.length
decreasing_by
  simp only [List.length_cons] at hdec ⊢
  omega

/-- Full Algorithm 2 (`alg:recreate`, `main.tex:326-350`): starts with `\tilde{E} = E'` and gives
every currently excluded item exactly one opportunity for insertion. -/
@[expose] public noncomputable def recreate {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) (s : Solution) : Solution :=
  (recreateLoop oracle s.excluded s).1

/-- Algorithm 2 terminates in exactly `rem.length` loop iterations (`main.tex:329, 347`). -/
public theorem recreateLoop_steps_eq {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) :
    ∀ (rem : List Rect) (s : Solution), (recreateLoop oracle rem s).2 = rem.length
  | [], s => by
    rw [recreateLoop]
    rfl
  | r :: rs, s => by
    rw [recreateLoop]
    dsimp only
    have hk : oracle.pickItem s (r :: rs) < (r :: rs).length :=
      oracle.pickItem_lt s (r :: rs) (List.cons_ne_nil _ _)
    have hlen := eraseIdxList_length (oracle.pickItem s (r :: rs)) (r :: rs) hk
    have hdec : (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)).length < (r :: rs).length :=
      by omega
    rw [recreateLoop_steps_eq oracle (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)) _]
    omega
termination_by rem _ => rem.length
decreasing_by
  simp only [List.length_cons] at hdec ⊢
  omega

/-- Joint invariants of Algorithm 2 (`alg:recreate`, `main.tex:318-366`):
for any valid non-empty-pattern solution `s` with `s.totalBinArea < aLim` and `rem ⊆ s.excluded`,
`recreateLoop` preserves `ValidFor inst`, `AllNonEmpty`, strict bin-area bound `< aLim`, and
only removes items from `excluded` (`s'.excluded ⊆ s.excluded`). -/
public theorem recreateLoop_invariants {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) :
    ∀ (rem : List Rect) (s : Solution),
      s.ValidFor inst →
      s.AllNonEmpty →
      (s.totalBinArea : WithTop ℝ) < aLim →
      rem.Subperm s.excluded →
      (recreateLoop oracle rem s).1.ValidFor inst ∧
      (recreateLoop oracle rem s).1.AllNonEmpty ∧
      ((recreateLoop oracle rem s).1.totalBinArea : WithTop ℝ) < aLim ∧
      (recreateLoop oracle rem s).1.excluded.Subperm s.excluded
  | [], s, hv, hne, harea, _ => by
    rw [recreateLoop]
    exact ⟨hv, hne, harea, List.Subperm.refl _⟩
  | r :: rs, s, hv, hne, harea, hsub => by
    rw [recreateLoop]
    dsimp only
    have hk : oracle.pickItem s (r :: rs) < (r :: rs).length :=
      oracle.pickItem_lt s (r :: rs) (List.cons_ne_nil _ _)
    have hlen := eraseIdxList_length (oracle.pickItem s (r :: rs)) (r :: rs) hk
    have hdec : (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)).length < (r :: rs).length :=
      by omega
    let e := (r :: rs)[oracle.pickItem s (r :: rs)]'hk
    have he : e ∈ s.excluded := hsub.subset (List.getElem_mem hk)
    have hstep := recreateApply_invariants hv hne he harea (oracle.chooseAction_valid s e)
    have hsub' : (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs)).Subperm
        (recreateApply s e (oracle.chooseAction s e)).excluded := by
      cases hact : oracle.chooseAction s e with
      | skip =>
        simp only [recreateApply]
        exact (eraseIdxList_sublist _ _).subperm.trans hsub
      | insertExisting patIdx path opt =>
        simp only [recreateApply]
        cases insertIntoPatterns e opt patIdx path s.patterns with
        | none => exact (eraseIdxList_sublist _ _).subperm.trans hsub
        | some ps' => exact subperm_eraseFirstRect_of_eraseIdx hk hsub
      | openNewBin bin opt =>
        classical
        simp only [recreateApply]
        split_ifs
        · exact subperm_eraseFirstRect_of_eraseIdx hk hsub
        · exact (eraseIdxList_sublist _ _).subperm.trans hsub
    have hrec := recreateLoop_invariants oracle
      (eraseIdxList (oracle.pickItem s (r :: rs)) (r :: rs))
      (recreateApply s e (oracle.chooseAction s e)) hstep.1 hstep.2.1 hstep.2.2.1 hsub'
    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.trans hstep.2.2.2.subperm⟩
termination_by rem _ => rem.length
decreasing_by
  simp only [List.length_cons] at hdec ⊢
  omega

private lemma sum_area_le_of_subperm {l₁ l₂ : List Rect} (h : l₁.Subperm l₂) :
    (l₁.map Rect.area).sum ≤ (l₂.map Rect.area).sum := by
  rcases h with ⟨t, hperm, hsub⟩
  rw [← (hperm.map Rect.area).sum_eq]
  clear hperm
  induction hsub with
  | slnil => exact le_rfl
  | @cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [a.area_nonneg]
  | @cons_cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- On a solution with a single excluded item `[e]`, Algorithm 2 applies `oracle.chooseAction s e`
once and terminates. -/
public theorem recreate_singleton {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) {s : Solution} {e : Rect} (hs : s.excluded = [e]) :
    recreate oracle s = recreateApply s e (oracle.chooseAction s e) := by
  unfold recreate
  rw [hs, recreateLoop]
  dsimp only
  have hk : oracle.pickItem s [e] < ([e] : List Rect).length :=
    oracle.pickItem_lt s [e] (List.cons_ne_nil _ _)
  have hk0 : oracle.pickItem s [e] = 0 := by
    simp only [List.length_singleton] at hk
    omega
  simp only [hk0, List.getElem_cons_zero, eraseIdxList]
  rw [recreateLoop]

/-- Algorithm 2 (`recreate`) preserves validity, non-empty patterns, strict bin-area limit
`totalBinArea < aLim`, and never increases excluded item area (`main.tex:318-366`). -/
public theorem recreate_invariants {inst : Instance} {aLim : WithTop ℝ}
    (oracle : RecreateOracle inst aLim) {s : Solution}
    (hv : s.ValidFor inst) (hne : s.AllNonEmpty)
    (harea : (s.totalBinArea : WithTop ℝ) < aLim) :
    (recreate oracle s).ValidFor inst ∧
    (recreate oracle s).AllNonEmpty ∧
    ((recreate oracle s).totalBinArea : WithTop ℝ) < aLim ∧
    (recreate oracle s).excluded.Subperm s.excluded ∧
    (recreate oracle s).excludedArea ≤ s.excludedArea := by
  have h := recreateLoop_invariants oracle s.excluded s hv hne harea (List.Subperm.refl _)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sum_area_le_of_subperm h.2.2.2⟩

end Papers.arxiv_2508_19306
