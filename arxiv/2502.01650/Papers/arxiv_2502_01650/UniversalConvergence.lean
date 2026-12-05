module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2502_01650.TransfiniteSeq
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.SetTheory.Cardinal.Finite
import all Papers.arxiv_2502_01650.TransfiniteSeq

/-!
# Infinitary Rubik's Cubes: Universal Convergence, Twist-Finiteness, and the $\mathrm{UC}_L$ Group

Persistence of illegality, bijective cluster actions of universally convergent sequences, the
equivalence between universal convergence and twist-finiteness, the submonoid $\mathbf{uc}_L$,
characterization and closure of `SameAction` on $\mathbf{uc}_L$, and the group structure and
uniformly bounded exponent of $\mathrm{UC}_L = \mathbf{uc}_L / {\sim}$ under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2502_01650.BasicSeq.trace_eq_of_fixes_cell`,
  `Papers.arxiv_2502_01650.BasicSeq.act_eq_of_fixes_clusterSet`,
  `Papers.arxiv_2502_01650.BasicTwist.finite_moves_cell`,
  `Papers.arxiv_2502_01650.BasicTwist.finite_moves_clusterSet`: trace invariance & twist support.
* `Papers.arxiv_2502_01650.illegality_persistent`, `Papers.arxiv_2502_01650.BasicSeq.ucBij`,
  `Papers.arxiv_2502_01650.BasicSeq.ucPerm`,
  `Papers.arxiv_2502_01650.BasicSeq.act_eq_permAct_ucPerm`: illegality & cluster bijections.
* `Papers.arxiv_2502_01650.isUniversallyConvergent_iff_isTwistFinite`,
  `Papers.arxiv_2502_01650.ucSubmonoid`,
  `Papers.arxiv_2502_01650.sameAction_iff_act_idLabelling`,
  `Papers.arxiv_2502_01650.exists_not_uc_act_idLabelling_eq_and_not_sameAction`,
  `Papers.arxiv_2502_01650.BasicSeq.IsUniversallyConvergent.of_sameAction`: twist-finiteness,
  $\mathbf{uc}_L$, identity-labelling criterion, counterexample, and `SameAction` closure.
* `Papers.arxiv_2502_01650.s24Exponent`, `Papers.arxiv_2502_01650.UCL`,
  `Papers.arxiv_2502_01650.FinCubeGroup.toUCL`,
  `Papers.arxiv_2502_01650.UCL.toCubeMonoidQuot`: the $\mathrm{UC}_L$ group and $S_{24}$ bound.

## Source correspondence
* `sec:observations` (`arXiv:2502.01650v1`, Section 3, lines 156–255): Observations 1–2,
  Lemmas 3, 5, 6, 7, Corollary 4, and Remark on non-universally-convergent sequences.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2502_01650
universe u v
variable {p : Parity} {k : CubeKind} {L : Type u}

/-! ### Ordinal and Cofinal Pigeonhole Helpers -/
private theorem ord_lt_add_one (a : Ordinal.{u}) : a < a + 1 := by simp
private theorem ord_add_one_lt_of_isSuccLimit {l ξ : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (hξ : ξ < l) : ξ + 1 < l := Order.succ_eq_add_one ξ ▸ hl.succ_lt hξ
private theorem exists_min_limit_not (P : Ordinal.{u} → Prop) (h0 : P 0)
    (hsucc : ∀ ξ, P ξ → P (ξ + 1)) {θ₀ : Ordinal.{u}} (hnot : ¬ P θ₀) :
    ∃ θ ≤ θ₀, Order.IsSuccLimit θ ∧ ¬ P θ ∧ ∀ η < θ, P η := by
  let B : Set Ordinal.{u} := {β | ¬ P β}; have hbb : BddBelow B := ⟨0, fun _ _ => zero_le⟩
  have hθ : sInf B ∈ B := csInf_mem ⟨θ₀, hnot⟩
  have hlt : ∀ η < sInf B, P η := fun η hη => by_contra fun h => not_lt_of_ge (csInf_le hbb h) hη
  have hne0 : sInf B ≠ 0 := fun e => hθ (e ▸ h0)
  have hs : ∀ ξ < sInf B, ξ + 1 < sInf B := fun ξ hξ =>
    lt_of_le_of_ne (Order.add_one_le_of_lt hξ) fun e => hθ (e ▸ hsucc ξ (hlt ξ hξ))
  have hlim : Order.IsSuccLimit (sInf B) := by
    revert hne0 hs; refine Ordinal.limitRecOn (sInf B) (fun h _ => (h rfl).elim)
      (fun ξ _ _ hs => (lt_irrefl (ξ + 1) (hs ξ (ord_lt_add_one ξ))).elim) fun _ hl _ _ _ => hl
  exact ⟨sInf B, csInf_le hbb hnot, hlim, hθ, hlt⟩
private theorem exists_lt_forall_le_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite)
    {l : Ordinal.{u}} (hl : 0 < l) (g : ι → Ordinal.{u}) (hg : ∀ i ∈ s, g i < l) :
    ∃ α < l, ∀ i ∈ s, g i ≤ α :=
  ⟨hs.toFinset.sup g, (Finset.sup_lt_iff (bot_le.trans_lt hl)).mpr fun _ hi =>
    hg _ (hs.mem_toFinset.mp hi), fun _ hi => Finset.le_sup (hs.mem_toFinset.mpr hi)⟩
private theorem cofinal_pigeonhole_of_finite {β : Type*} {s : Set β} (hs : s.Finite)
    {l : Ordinal.{u}} (hl : 0 < l) (P : Ordinal.{u} → β → Prop)
    (hP : ∀ α < l, ∃ ξ, ∃ _ : ξ < l, α ≤ ξ ∧ ∃ x ∈ s, P ξ x) :
    ∃ x ∈ s, ∀ α < l, ∃ ξ, ∃ _ : ξ < l, α ≤ ξ ∧ P ξ x := by
  classical
  by_contra hc; push Not at hc; choose g hg_lt hg_not using hc
  let g' : β → Ordinal.{u} := fun x => if hx : x ∈ s then g x hx else 0
  obtain ⟨α, hα, hle⟩ := exists_lt_forall_le_of_finite hs hl g' fun x hx => by simp [g', hx, hg_lt]
  obtain ⟨ξ, hξ, hαξ, x, hx, hPx⟩ := hP α hα
  exact hg_not x hx ξ hξ ((by simpa [g', hx] using hle x hx : g x hx ≤ α).trans hαξ) hPx
private theorem limitCellVal_eq_of_eventually_const {X : Type v} {l : Ordinal.{u}}
    (prev : ∀ ξ < l, Option X) {α : Ordinal.{u}} (hα : α < l) (v : Option X)
    (hconst : ∀ ξ (hξ : ξ < l), α ≤ ξ → prev ξ hξ = v) : limitCellVal l prev = v := by
  cases v with
  | some x => exact (limitCellVal_eq_some_iff l prev x).mpr ⟨α, hα, hconst⟩
  | none =>
    rw [limitCellVal_eq_none_iff]; intro x β hβ
    refine ⟨max α β, max_lt hα hβ, le_max_right _ _, ?_⟩
    rw [hconst (max α β) (max_lt hα hβ) (le_max_left α β)]; nofun

/-! ### Part 1: Cell/Cluster-Fixing Trace API and Finite Twist Support -/
private theorem movesCell_injective (c : Cell p k L) :
    Function.Injective (fun t : {t : BasicTwist p k L | t.toPerm c ≠ c} =>
      (t.1.axis, t.1.power)) := fun t₁ t₂ h => by
  have hax : t₁.1.axis = t₂.1.axis := congrArg Prod.fst h
  have hs₁ : c.coord t₁.1.axis = t₁.1.slice := by_contra fun h' => t₁.2 (t₁.1.toPerm_apply_of_ne h')
  have hs₂ : c.coord t₂.1.axis = t₂.1.slice := by_contra fun h' => t₂.2 (t₂.1.toPerm_apply_of_ne h')
  exact Subtype.ext (BasicTwist.ext hax
    (hs₁.symm.trans ((congrArg c.coord hax).trans hs₂)) (congrArg Prod.snd h))
/-- Each cell is moved non-trivially by only finitely many basic twists. -/
theorem BasicTwist.finite_moves_cell (c : Cell p k L) :
    {t : BasicTwist p k L | t.toPerm c ≠ c}.Finite := Finite.of_injective _ (movesCell_injective c)
/-- At most $9$ basic twists move any given cell $c$. -/
theorem BasicTwist.natCard_moves_cell_le (c : Cell p k L) :
    Nat.card {t : BasicTwist p k L | t.toPerm c ≠ c} ≤ 9 := by
  have hcard : Nat.card (Axis × TwistPower) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Axis.card, TwistPower.card]
  exact hcard ▸ Nat.card_le_card_of_injective _ (movesCell_injective c)
/-- Only finitely many basic twists move any cell in `clusterSet c`. -/
theorem BasicTwist.finite_moves_clusterSet (c : Cell p k L) :
    {t : BasicTwist p k L | ∃ d ∈ clusterSet c, t.toPerm d ≠ d}.Finite :=
  ((finite_clusterSet c).biUnion fun d _ => BasicTwist.finite_moves_cell d).subset
    fun _ ⟨_, hd, htd⟩ => Set.mem_biUnion hd htd

/-- If every move of `s` in $[\alpha, \theta)$ fixes `c`, the trace at `c` is constant on
$[\alpha, \theta]$. -/
theorem BasicSeq.trace_eq_of_fixes_cell_on {X : Type v} (s : BasicSeq p k L)
    (f₀ : Labelling p k L X) (c : Cell p k L) {α θ : Ordinal.{u}} (hαθ : α ≤ θ)
    (hfix : ∀ η (hη : η < s.len), α ≤ η → η < θ → (s.moves ⟨η, hη⟩).toPerm c = c) :
    s.trace f₀ θ c = s.trace f₀ α c := by
  revert hαθ hfix
  refine Ordinal.limitRecOn θ (fun hα0 _ => by rw [nonpos_iff_eq_zero.mp hα0]) ?_ ?_
  · intro η ih hα hfix; rcases eq_or_lt_of_le hα with rfl | hlt; · rfl
    have hαη : α ≤ η := Order.le_of_lt_add_one hlt
    have ih' := ih hαη fun ξ hξ hαξ hξη => hfix ξ hξ hαξ (hξη.trans (ord_lt_add_one η))
    by_cases hlen : η < s.len
    · have hinv : (s.moves ⟨η, hlen⟩).toPerm⁻¹ c = c :=
        ((s.moves ⟨η, hlen⟩).toPerm.symm_apply_eq).mpr (hfix η hlen hαη (ord_lt_add_one η)).symm
      rw [s.trace_add_one_of_lt f₀ hlen, permAct_apply, hinv, ih']
    · rw [s.trace_add_one_of_ge f₀ (le_of_not_gt hlen), ih']
  · intro l hl ih hαl hfix; rcases eq_or_lt_of_le hαl with rfl | hαlt; · rfl
    rw [s.trace_limit f₀ hl c]
    exact limitCellVal_eq_of_eventually_const (fun ξ _ => s.trace f₀ ξ c) hαlt (s.trace f₀ α c)
      fun ξ hξ hαξ => ih ξ hξ hαξ fun η hη hαη hηξ => hfix η hη hαη (hηξ.trans hξ)
theorem BasicSeq.trace_eq_of_fixes_cell {X : Type v} (s : BasicSeq p k L) (f₀ : Labelling p k L X)
    (c : Cell p k L) (hfix : ∀ i : Set.Iio s.len, (s.moves i).toPerm c = c) (η : Ordinal.{u}) :
    s.trace f₀ η c = f₀ c := by
  rw [s.trace_eq_of_fixes_cell_on f₀ c zero_le (fun ξ hξ _ _ => hfix ⟨ξ, hξ⟩), s.trace_zero]
theorem BasicSeq.act_eq_of_fixes_cell {X : Type v} (s : BasicSeq p k L) (f₀ : Labelling p k L X)
    (c : Cell p k L) (hfix : ∀ i : Set.Iio s.len, (s.moves i).toPerm c = c) :
    s.act f₀ c = f₀ c := by rw [s.act_def]; exact s.trace_eq_of_fixes_cell f₀ c hfix s.len
theorem BasicSeq.trace_eq_of_fixes_clusterSet {X : Type v} (s : BasicSeq p k L)
    (f₀ : Labelling p k L X) (c : Cell p k L)
    (hfix : ∀ i : Set.Iio s.len, ∀ d ∈ clusterSet c, (s.moves i).toPerm d = d)
    (η : Ordinal.{u}) {d : Cell p k L} (hd : d ∈ clusterSet c) : s.trace f₀ η d = f₀ d :=
  s.trace_eq_of_fixes_cell f₀ d (fun i => hfix i d hd) η
theorem BasicSeq.act_eq_of_fixes_clusterSet {X : Type v} (s : BasicSeq p k L)
    (f₀ : Labelling p k L X) (c : Cell p k L)
    (hfix : ∀ i : Set.Iio s.len, ∀ d ∈ clusterSet c, (s.moves i).toPerm d = d)
    {d : Cell p k L} (hd : d ∈ clusterSet c) : s.act f₀ d = f₀ d :=
  s.act_eq_of_fixes_cell f₀ d fun i => hfix i d hd

/-! ### Part 2: Persistence of Illegality -/

private theorem trace_exists_none_in_clusterSet {X : Type v} (s : BasicSeq p k L)
    {f₀ : Labelling p k L X} {c₀ : Cell p k L} (hc₀ : f₀ c₀ = none) (η : Ordinal.{u}) :
    ∃ c ∈ clusterSet c₀, s.trace f₀ η c = none := by
  refine Ordinal.limitRecOn η ⟨c₀, self_mem_clusterSet c₀, by simpa using hc₀⟩ ?_ ?_
  · intro ζ ⟨c, hc, hnone⟩; by_cases hlt : ζ < s.len
    · let t := s.moves ⟨ζ, hlt⟩
      have hinv : t.toPerm⁻¹ (t.toPerm c) = c := t.toPerm.symm_apply_apply c
      refine ⟨t.toPerm c, (clusterSet_eq_iff.mpr hc) ▸ t.toPerm_mem_clusterSet c, ?_⟩
      rw [s.trace_add_one_of_lt f₀ hlt, permAct_apply, hinv, hnone]
    · rw [s.trace_add_one_of_ge f₀ (le_of_not_gt hlt)]; exact ⟨c, hc, hnone⟩
  · intro l hl ih
    obtain ⟨c, hc, hcf⟩ := cofinal_pigeonhole_of_finite (finite_clusterSet c₀) hl.bot_lt
      (fun ξ d => s.trace f₀ ξ d = none) fun α hα => ⟨α, hα, le_rfl, ih α hα⟩
    refine ⟨c, hc, ?_⟩; rw [s.trace_limit f₀ hl c, limitCellVal_eq_none_iff]; intro x α hα
    obtain ⟨ξ, hξ, hαξ, hnone⟩ := hcf α hα; exact ⟨ξ, hξ, hαξ, by rw [hnone]; nofun⟩
theorem BasicSeq.not_isLegal_act_of_not_isLegal {X : Type v} (s : BasicSeq p k L)
    {f₀ : Labelling p k L X} (hf₀ : ¬ f₀.IsLegal) : ¬ (s.act f₀).IsLegal := by
  rw [Labelling.isLegal_def] at hf₀ ⊢; push Not at hf₀ ⊢; obtain ⟨c₀, hc₀⟩ := hf₀
  obtain ⟨c, _, hc⟩ := trace_exists_none_in_clusterSet s hc₀ s.len; exact ⟨c, by rwa [s.act_def]⟩
/-- No legal configuration is accessible from an illegal configuration in any ordinal number of
moves. -/
theorem illegality_persistent {f₀ : Config p k L} (hf₀ : ¬ f₀.IsLegal) (f : Config p k L)
    (hacc : IsAccessibleFrom f₀ f) : ¬ f.IsLegal := by
  obtain ⟨s, rfl⟩ := (isAccessibleFrom_def f₀ f).mp hacc
  exact s.not_isLegal_act_of_not_isLegal hf₀
theorem BasicSeq.IsConvergentOver.trace_isLegal {X : Type v} {s : BasicSeq p k L}
    {f₀ : Labelling p k L X} (hs : s.IsConvergentOver f₀) {η : Ordinal.{u}} (hη : η ≤ s.len) :
    (s.trace f₀ η).IsLegal := by
  by_contra hnot; have hact := (s.drop η hη).not_isLegal_act_of_not_isLegal hnot
  rw [← s.act_take f₀ hη, ← BasicSeq.act_concat, s.take_concat_drop η hη] at hact
  exact hact ((s.isConvergentOver_def f₀).mp hs)
theorem BasicSeq.IsConvergentOver.take {X : Type v} {s : BasicSeq p k L} {f₀ : Labelling p k L X}
    (hs : s.IsConvergentOver f₀) (θ : Ordinal.{u}) (hθ : θ ≤ s.len) :
    (s.take θ hθ).IsConvergentOver f₀ := by
  rw [BasicSeq.isConvergentOver_def, s.act_take f₀ hθ]; exact hs.trace_isLegal hθ
theorem BasicSeq.IsUniversallyConvergent.trace_isLegal {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) {η : Ordinal.{u}} (hη : η ≤ s.len) :
    (s.trace idLabelling η).IsLegal :=
  ((s.isConvergentOver_def idLabelling).mpr (s.isUniversallyConvergent_def.mp hs)).trace_isLegal hη
theorem BasicSeq.IsUniversallyConvergent.take {s : BasicSeq p k L} (hs : s.IsUniversallyConvergent)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) : (s.take θ hθ).IsUniversallyConvergent := by
  rw [BasicSeq.isUniversallyConvergent_def, s.act_take idLabelling hθ]; exact hs.trace_isLegal hθ

/-! ### Part 3: Cluster Bijectivity and Action on Arbitrary Labellings -/

private theorem trace_idLabelling_cluster_and_inj (s : BasicSeq p k L)
    (hs : s.IsUniversallyConvergent) (η : Ordinal.{u}) : η ≤ s.len →
      (∀ c : Cell p k L, ∃ d ∈ clusterSet c, s.trace idLabelling η c = some d) ∧
      (∀ c₁ c₂ : Cell p k L, s.trace idLabelling η c₁ = s.trace idLabelling η c₂ → c₁ = c₂) := by
  refine Ordinal.limitRecOn η
    (fun _ => ⟨fun c => ⟨c, self_mem_clusterSet c, by simp⟩, fun _ _ h => by simpa using h⟩) ?_ ?_
  · intro ζ ih hζ1; have hζ : ζ < s.len := (ord_lt_add_one ζ).trans_le hζ1
    obtain ⟨hcl, hinj⟩ := ih hζ.le; let t := s.moves ⟨ζ, hζ⟩
    refine ⟨fun c => ?_, fun _ _ h => ?_⟩
    · obtain ⟨d, hd, hval⟩ := hcl (t.toPerm⁻¹ c)
      have hmem : t.toPerm⁻¹ c ∈ clusterSet c := t.toPerm_inv ▸ t.inv.toPerm_mem_clusterSet c
      refine ⟨d, (clusterSet_eq_iff.mpr hmem) ▸ hd, ?_⟩
      rw [s.trace_add_one_of_lt idLabelling hζ, permAct_apply, hval]
    · rw [s.trace_add_one_of_lt idLabelling hζ, permAct_apply, permAct_apply] at h
      exact t.toPerm⁻¹.injective (hinj _ _ h)
  · intro l hl ih hl_le
    have hleg := (Labelling.isLegal_def _).mp (hs.trace_isLegal hl_le)
    refine ⟨fun c => ?_, fun c₁ c₂ h => ?_⟩
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hleg c)
      have hd' := hd; rw [s.trace_limit idLabelling hl c, limitCellVal_eq_some_iff] at hd'
      obtain ⟨α, hα, hstab⟩ := hd'; obtain ⟨d₀, hd₀, hαval⟩ := (ih α hα (hα.le.trans hl_le)).1 c
      exact ⟨d, Option.some.inj (hαval.symm.trans (hstab α hα le_rfl)) ▸ hd₀, hd⟩
    · obtain ⟨d, hd₁⟩ := Option.ne_none_iff_exists'.mp (hleg c₁)
      have hd₂ : s.trace idLabelling l c₂ = some d := h.symm.trans hd₁
      rw [s.trace_limit idLabelling hl c₁, limitCellVal_eq_some_iff] at hd₁
      rw [s.trace_limit idLabelling hl c₂, limitCellVal_eq_some_iff] at hd₂
      obtain ⟨α₁, hα₁, hstab₁⟩ := hd₁; obtain ⟨α₂, hα₂, hstab₂⟩ := hd₂
      have hζ : max α₁ α₂ < l := max_lt hα₁ hα₂
      exact (ih _ hζ (hζ.le.trans hl_le)).2 c₁ c₂
        ((hstab₁ _ hζ (le_max_left α₁ α₂)).trans (hstab₂ _ hζ (le_max_right α₁ α₂)).symm)
private theorem image_clusterSet_eq_of_inj {g : Cell p k L → Cell p k L} (hg : Function.Injective g)
    (hcl : ∀ c, g c ∈ clusterSet c) (c : Cell p k L) : g '' clusterSet c = clusterSet c := by
  have : Finite (clusterSet c) := finite_clusterSet c
  let gr : clusterSet c → clusterSet c := fun x =>
    ⟨g x.1, by simpa [clusterSet_eq_iff.mpr x.2] using hcl x.1⟩
  have hsurj := Finite.surjective_of_injective (f := gr) fun _ _ h =>
    Subtype.ext (hg (congrArg Subtype.val h))
  ext d; refine ⟨fun ⟨x, hx, heq⟩ => heq ▸ (clusterSet_eq_iff.mpr hx) ▸ hcl x, fun hd => ?_⟩
  obtain ⟨x, hx⟩ := hsurj ⟨d, hd⟩; exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Cell bijection induced on `idLabelling` by a universally convergent sequence `s`, satisfying
`s.act idLabelling c = some (s.ucBij hs c)`. -/
noncomputable def BasicSeq.ucBij (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent) :
    Equiv.Perm (Cell p k L) := by
  have hmain := trace_idLabelling_cluster_and_inj s hs s.len le_rfl
  let g : Cell p k L → Cell p k L := fun c => (hmain.1 c).choose
  have hg_spec : ∀ c, g c ∈ clusterSet c ∧ s.act idLabelling c = some (g c) := fun c => by
    rw [s.act_def]; exact (hmain.1 c).choose_spec
  have hg_inj : Function.Injective g := fun c₁ c₂ heq => hmain.2 c₁ c₂ <| by
    rw [← s.act_def, (hg_spec c₁).2, (hg_spec c₂).2, heq]
  refine Equiv.ofBijective g ⟨hg_inj, fun e => ?_⟩
  have he : e ∈ g '' clusterSet e := by
    rw [image_clusterSet_eq_of_inj hg_inj (fun c => (hg_spec c).1) e]; exact self_mem_clusterSet e
  obtain ⟨x, -, hx⟩ := he; exact ⟨x, hx⟩
@[simp] theorem BasicSeq.act_idLabelling_eq_some_ucBij (s : BasicSeq p k L)
    (hs : s.IsUniversallyConvergent) (c : Cell p k L) :
    s.act idLabelling c = some (s.ucBij hs c) := by
  let hmain := trace_idLabelling_cluster_and_inj s hs s.len le_rfl
  change s.act idLabelling c = some (hmain.1 c).choose
  rw [s.act_def]; exact (hmain.1 c).choose_spec.2
private theorem trace_idLabelling_eq_some_ucBij_take (s : BasicSeq p k L) {η : Ordinal.{u}}
    (hη : η ≤ s.len) (huc : (s.take η hη).IsUniversallyConvergent) (c : Cell p k L) :
    s.trace idLabelling η c = some ((s.take η hη).ucBij huc c) := by
  rw [← s.act_take idLabelling hη]; exact (s.take η hη).act_idLabelling_eq_some_ucBij huc c
theorem BasicSeq.ucBij_mem_clusterSet (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent)
    (c : Cell p k L) : s.ucBij hs c ∈ clusterSet c :=
  ((trace_idLabelling_cluster_and_inj s hs s.len le_rfl).1 c).choose_spec.1
@[simp] theorem BasicSeq.clusterSet_ucBij (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent)
    (c : Cell p k L) : clusterSet (s.ucBij hs c) = clusterSet c :=
  clusterSet_eq_iff.mpr (s.ucBij_mem_clusterSet hs c)
/-- A universally convergent sequence maps every cell cluster bijectively onto itself when applied
to the identity labelling. -/
theorem BasicSeq.image_ucBij_clusterSet (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent)
    (c : Cell p k L) : (s.ucBij hs) '' clusterSet c = clusterSet c :=
  image_clusterSet_eq_of_inj (s.ucBij hs).injective (s.ucBij_mem_clusterSet hs) c
/-- Forward cell permutation `(s.ucBij hs)⁻¹` induced by a universally convergent sequence `s`. -/
noncomputable def BasicSeq.ucPerm (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent) :
    Equiv.Perm (Cell p k L) := (s.ucBij hs)⁻¹
theorem BasicSeq.ucPerm_def (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent) :
    s.ucPerm hs = (s.ucBij hs)⁻¹ := by rfl
@[simp] theorem BasicSeq.ucPerm_inv (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent) :
    (s.ucPerm hs)⁻¹ = s.ucBij hs := inv_inv (s.ucBij hs)
theorem BasicSeq.ucPerm_mem_clusterSet (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent)
    (c : Cell p k L) : s.ucPerm hs c ∈ clusterSet c := by
  have h : c ∈ (s.ucBij hs) '' clusterSet c :=
    (s.image_ucBij_clusterSet hs c).symm ▸ self_mem_clusterSet c
  obtain ⟨_, -, rfl⟩ := h; simp [BasicSeq.ucPerm]

private theorem trace_eq_apply_ucBij_take {X : Type v} (s : BasicSeq p k L)
    (hs : s.IsUniversallyConvergent) (f : Labelling p k L X) (η : Ordinal.{u}) :
    ∀ (hη : η ≤ s.len) (c : Cell p k L),
      s.trace f η c = f ((s.take η hη).ucBij (hs.take η hη) c) := by
  refine Ordinal.limitRecOn η ?_ ?_ ?_
  · intro h0 c; have h1 := trace_idLabelling_eq_some_ucBij_take s h0 (hs.take 0 h0) c
    rw [s.trace_zero, idLabelling_apply] at h1; rw [s.trace_zero, Option.some.inj h1.symm]
  · intro ζ ih hζ1 c; have hζ : ζ < s.len := (ord_lt_add_one ζ).trans_le hζ1
    let t := s.moves ⟨ζ, hζ⟩
    have h1 := trace_idLabelling_eq_some_ucBij_take s hζ1 (hs.take (ζ + 1) hζ1) c
    have h2 := trace_idLabelling_eq_some_ucBij_take s hζ.le (hs.take ζ hζ.le) (t.toPerm⁻¹ c)
    rw [s.trace_add_one_of_lt idLabelling hζ, permAct_apply, h2] at h1
    rw [s.trace_add_one_of_lt f hζ, permAct_apply, ih hζ.le (t.toPerm⁻¹ c), Option.some.inj h1]
  · intro l hl ih hl_le c; let d := (s.take l hl_le).ucBij (hs.take l hl_le) c
    have hid : s.trace idLabelling l c = some d :=
      trace_idLabelling_eq_some_ucBij_take s hl_le (hs.take l hl_le) c
    rw [s.trace_limit idLabelling hl c, limitCellVal_eq_some_iff] at hid
    obtain ⟨α, hα, hstab⟩ := hid; rw [s.trace_limit f hl c]
    refine limitCellVal_eq_of_eventually_const (fun ξ _ => s.trace f ξ c) hα (f d)
      fun ξ hξ hαξ => ?_
    have hξ_le : ξ ≤ s.len := hξ.le.trans hl_le
    have h1 := (hstab ξ hξ hαξ).symm.trans
      (trace_idLabelling_eq_some_ucBij_take s hξ_le (hs.take ξ hξ_le) c)
    rw [ih ξ hξ hξ_le c, Option.some.inj h1]
/-- A universally convergent sequence `s` acts on every labelling `f` as
`permAct (s.ucPerm hs) f`. -/
theorem BasicSeq.act_eq_permAct_ucPerm {X : Type v} (s : BasicSeq p k L)
    (hs : s.IsUniversallyConvergent) (f : Labelling p k L X) :
    s.act f = permAct (s.ucPerm hs) f := by
  ext c : 1
  rw [s.act_def, trace_eq_apply_ucBij_take s hs f s.len le_rfl c, permAct_apply, s.ucPerm_inv]
  have h1 := trace_idLabelling_eq_some_ucBij_take s le_rfl (hs.take s.len le_rfl) c
  rw [← s.act_def, s.act_idLabelling_eq_some_ucBij hs c] at h1; rw [Option.some.inj h1]
theorem BasicSeq.IsUniversallyConvergent.isConvergentOver {X : Type v} {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) {f : Labelling p k L X} (hf : f.IsLegal) :
    s.IsConvergentOver f := by
  rw [BasicSeq.isConvergentOver_def, s.act_eq_permAct_ucPerm hs f, isLegal_permAct_iff]; exact hf

/-! ### Part 4: Universal Convergence $\iff$ Twist-Finiteness -/

/-- Every twist-finite sequence is universally convergent (unconditionally for all `p`, `k`,
`L`). -/
theorem BasicSeq.IsTwistFinite.isUniversallyConvergent {s : BasicSeq p k L}
    (hs : s.IsTwistFinite) : s.IsUniversallyConvergent := by
  suffices h : ∀ η : Ordinal.{u}, η ≤ s.len → (s.trace idLabelling η).IsLegal by
    rw [BasicSeq.isUniversallyConvergent_def, s.act_def]; exact h s.len le_rfl
  intro η; refine Ordinal.limitRecOn η (fun _ => by simp) ?_ ?_
  · intro ζ ih hζ1; have hζ : ζ < s.len := (ord_lt_add_one ζ).trans_le hζ1
    rw [s.trace_add_one_of_lt idLabelling hζ, isLegal_permAct_iff]; exact ih hζ.le
  · intro l hl ih hl_le; rw [Labelling.isLegal_def]; intro c
    let I : Set (Set.Iio l) := {i : Set.Iio l | (s.moves ⟨i.1, i.2.trans_le hl_le⟩).toPerm c ≠ c}
    have hI_fin : I.Finite := by
      have htf := (BasicSeq.isTwistFinite_def _).mp (hs.take l hl_le)
      exact ((BasicTwist.finite_moves_cell c).biUnion fun t _ => htf t).subset
        fun i hi => Set.mem_biUnion hi (BasicSeq.take_moves s l hl_le i)
    obtain ⟨α, hα, hle⟩ := exists_lt_forall_le_of_finite hI_fin hl.bot_lt (fun i => i.1 + 1)
      fun i _ => ord_add_one_lt_of_isSuccLimit hl i.2
    have hfix : ∀ ξ (hξ : ξ < s.len), α ≤ ξ → ξ < l → (s.moves ⟨ξ, hξ⟩).toPerm c = c := by
      intro ξ hξ hαξ hξl; by_contra hne
      exact not_lt_of_ge ((hle ⟨ξ, hξl⟩ hne).trans hαξ) (ord_lt_add_one ξ)
    rw [s.trace_eq_of_fixes_cell_on idLabelling c hα.le hfix]
    exact (Labelling.isLegal_def _).mp (ih α hα (hα.le.trans hl_le)) c

/-- If `s` is universally convergent and a basic twist `t` moves at least one cell `c`
non-trivially, then `t` occurs only finitely many times in `s`. -/
theorem BasicSeq.finite_occurrences_of_isUniversallyConvergent_of_moves_cell {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) {t : BasicTwist p k L} {c : Cell p k L}
    (hc : t.toPerm c ≠ c) : {i : Set.Iio s.len | s.moves i = t}.Finite := by
  by_contra hinf
  let Q : Ordinal.{u} → Prop := fun η => ∃ hη : η < s.len, s.moves ⟨η, hη⟩ = t
  let P : Ordinal.{u} → Prop := fun β => {η : Ordinal.{u} | η < β ∧ Q η}.Finite
  have hP0 : P 0 := Set.finite_empty.subset fun _ ⟨h0, _⟩ => (not_lt_of_ge zero_le h0).elim
  have hPs : ∀ ξ, P ξ → P (ξ + 1) := fun ξ hξ =>
    (hξ.union (Set.finite_singleton ξ)).subset fun η ⟨h1, h2⟩ =>
      (eq_or_lt_of_le (Order.le_of_lt_add_one h1)).symm.imp (fun h => ⟨h, h2⟩) id
  have hnot : ¬ P s.len := fun hfin => hinf ((hfin.preimage Subtype.val_injective.injOn).subset
    fun i hi => ⟨i.2, i.2, hi⟩)
  obtain ⟨θ, hθ_le, hl, hθ_not, hlt_fin⟩ := exists_min_limit_not P hP0 hPs hnot
  have hunb : ∀ α < θ, ∃ η < θ, α ≤ η ∧ Q η := fun α hα => by
    by_contra hall; push Not at hall
    exact hθ_not ((hlt_fin α hα).subset fun η ⟨h1, h2⟩ =>
      ⟨lt_of_not_ge fun hge => hall η h1 hge h2, h2⟩)
  let s' := s.take θ hθ_le; have hs' : s'.IsUniversallyConvergent := hs.take θ hθ_le
  have hd₁ := trace_idLabelling_eq_some_ucBij_take s hθ_le hs' c
  have hd₂ := trace_idLabelling_eq_some_ucBij_take s hθ_le hs' (t.toPerm c)
  rw [s.trace_limit idLabelling hl c, limitCellVal_eq_some_iff] at hd₁
  rw [s.trace_limit idLabelling hl (t.toPerm c), limitCellVal_eq_some_iff] at hd₂
  obtain ⟨α₁, hα₁, hstab₁⟩ := hd₁; obtain ⟨α₂, hα₂, hstab₂⟩ := hd₂
  obtain ⟨η, hη, hmax_η, hη_len, hmov⟩ := hunb (max α₁ α₂) (max_lt hα₁ hα₂)
  have hv₂ := hstab₂ (η + 1) (ord_add_one_lt_of_isSuccLimit hl hη)
    ((le_max_right α₁ α₂).trans (hmax_η.trans (ord_lt_add_one η).le))
  have hinv : t.toPerm⁻¹ (t.toPerm c) = c := t.toPerm.symm_apply_apply c
  have hv₁ : s.trace idLabelling (η + 1) (t.toPerm c) = some (s'.ucBij hs' c) := by
    rw [s.trace_add_one_of_lt idLabelling hη_len, hmov, permAct_apply, hinv]
    exact hstab₁ η hη ((le_max_left α₁ α₂).trans hmax_η)
  exact hc ((s'.ucBij hs').injective (Option.some.inj (hv₁.symm.trans hv₂)).symm)

/-- When `L` is nonempty, every basic twist moves at least one cell non-trivially. -/
theorem BasicTwist.exists_moves_cell [Nonempty L] (t : BasicTwist p k L) :
    ∃ c : Cell p k L, t.toPerm c ≠ c := by
  obtain ⟨r₀⟩ := ‹Nonempty L›; by_cases hext : t.slice.IsExtreme
  · obtain ⟨sgn, hsgn⟩ := (ExtCoord.isExtreme_iff t.slice).mp hext
    let f : Face := ⟨t.axis, sgn⟩
    let c := Cell.ofFacePlane (p := p) (k := k) f (.pos r₀) (.pos r₀)
    refine ⟨c, fun heq => ?_⟩
    have hc : c.coord t.axis = t.slice := (Cell.ofFacePlane_coord_axis f _ _).trans hsgn.symm
    have hcn : c.coord f.axis.next = .inner (.pos r₀) := Cell.ofFacePlane_coord_next f _ _
    have hcp : c.coord f.axis.prev = .inner (.pos r₀) := Cell.ofFacePlane_coord_prev f _ _
    rw [t.toPerm_apply_of_eq hc] at heq
    have hn := congrFun (congrArg Cell.coord heq) f.axis.next
    have hp := congrFun (congrArg Cell.coord heq) f.axis.prev
    cases hax : t.axis <;> simp [f, hax] at hcn hcp <;>
      cases hpw : t.power <;> simp [f, hax, hpw, pow_succ, Equiv.Perm.mul_apply, hcn, hcp] at hn hp
  · obtain ⟨a, ha⟩ := (ExtCoord.isInner_iff t.slice).mp
      ((ExtCoord.not_isExtreme_iff_isInner _).mp hext)
    let f : Face := ⟨t.axis.next, .pos⟩
    let c := Cell.ofFacePlane (p := p) (k := k) f (.pos r₀) a
    refine ⟨c, fun heq => ?_⟩
    have hf_prev : f.axis.prev = t.axis := by cases hax : t.axis <;> simp [f, hax]
    have hc : c.coord t.axis = t.slice := by rw [← hf_prev, Cell.ofFacePlane_coord_prev, ha]
    have hca : c.coord f.axis = .posInf := by simpa [f] using Cell.ofFacePlane_coord_axis f _ _
    have hcn : c.coord f.axis.next = .inner (.pos r₀) := Cell.ofFacePlane_coord_next f _ _
    rw [t.toPerm_apply_of_eq hc] at heq; have hn := congrFun (congrArg Cell.coord heq) f.axis
    cases hax : t.axis <;> simp [f, hax] at hca hcn <;>
      cases hpw : t.power <;> simp [f, hax, hpw, pow_succ, Equiv.Perm.mul_apply, hca, hcn] at hn
theorem BasicSeq.IsUniversallyConvergent.isTwistFinite [Nonempty L] {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) : s.IsTwistFinite :=
  (s.isTwistFinite_def).mpr fun t => let ⟨_, hc⟩ := t.exists_moves_cell
    s.finite_occurrences_of_isUniversallyConvergent_of_moves_cell hs hc
/-- A basic sequence is universally convergent if and only if it is twist-finite. -/
theorem isUniversallyConvergent_iff_isTwistFinite [Nonempty L] (s : BasicSeq p k L) :
    s.IsUniversallyConvergent ↔ s.IsTwistFinite :=
  ⟨BasicSeq.IsUniversallyConvergent.isTwistFinite, BasicSeq.IsTwistFinite.isUniversallyConvergent⟩

/-! ### Part 5: Submonoid $\mathbf{uc}_L$ -/

@[simp] theorem BasicSeq.isUniversallyConvergent_one :
    (1 : BasicSeq p k L).IsUniversallyConvergent :=
  BasicSeq.one_def ▸ BasicSeq.isUniversallyConvergent_empty
theorem BasicSeq.IsUniversallyConvergent.concat {s₁ s₂ : BasicSeq p k L}
    (h₁ : s₁.IsUniversallyConvergent) (h₂ : s₂.IsUniversallyConvergent) :
    (s₁.concat s₂).IsUniversallyConvergent := by
  rw [BasicSeq.isUniversallyConvergent_def, BasicSeq.act_concat,
    s₁.act_eq_permAct_ucPerm h₁, s₂.act_eq_permAct_ucPerm h₂]; simp
theorem BasicSeq.IsUniversallyConvergent.mul {τ σ : BasicSeq p k L}
    (hτ : τ.IsUniversallyConvergent) (hσ : σ.IsUniversallyConvergent) :
    (τ * σ).IsUniversallyConvergent := hσ.concat hτ
@[simp] theorem BasicSeq.ucPerm_one :
    (1 : BasicSeq p k L).ucPerm BasicSeq.isUniversallyConvergent_one = 1 := by
  refine inv_injective (Equiv.Perm.ext fun c => ?_)
  have h1 := (1 : BasicSeq p k L).act_idLabelling_eq_some_ucBij
    BasicSeq.isUniversallyConvergent_one c
  rw [BasicSeq.act_one, idLabelling_apply] at h1; simpa using Option.some.inj h1.symm
@[simp] theorem BasicSeq.ucPerm_mul {τ σ : BasicSeq p k L}
    (hτ : τ.IsUniversallyConvergent) (hσ : σ.IsUniversallyConvergent) :
    (τ * σ).ucPerm (hτ.mul hσ) = τ.ucPerm hτ * σ.ucPerm hσ := by
  refine inv_injective (Equiv.Perm.ext fun c => ?_)
  have h1 := (τ * σ).act_idLabelling_eq_some_ucBij (hτ.mul hσ) c
  rw [BasicSeq.act_mul, σ.act_eq_permAct_ucPerm hσ, τ.act_eq_permAct_ucPerm hτ,
    ← permAct_mul, permAct_apply, idLabelling_apply, ← BasicSeq.ucPerm_inv] at h1
  exact Option.some.inj h1.symm
/-- The universally convergent basic sequences form a submonoid $\mathbf{uc}_L$ of
$\mathbf{m}_L$. -/
noncomputable def ucSubmonoid (p : Parity) (k : CubeKind) (L : Type u) :
    Submonoid (BasicSeq p k L) where
  carrier := {s | s.IsUniversallyConvergent}
  one_mem' := BasicSeq.isUniversallyConvergent_one
  mul_mem' hτ hσ := hτ.mul hσ
@[simp] theorem mem_ucSubmonoid_iff {s : BasicSeq p k L} :
    s ∈ ucSubmonoid p k L ↔ s.IsUniversallyConvergent := Iff.rfl
/-- Canonical monoid homomorphism $\mathbf{uc}_L \to \mathrm{Perm}(\mathrm{Cell})$ mapping a
universally convergent sequence to its forward cell permutation. -/
noncomputable def ucPermHom : ucSubmonoid p k L →* Equiv.Perm (Cell p k L) where
  toFun a := a.1.ucPerm a.2
  map_one' := BasicSeq.ucPerm_one
  map_mul' a b := BasicSeq.ucPerm_mul a.2 b.2

/-! ### Part 6: Equivalence on $\mathbf{uc}_L$ via Identity Labelling and Counterexample -/

theorem sameAction_iff_ucPerm_eq {σ τ : BasicSeq p k L}
    (hσ : σ.IsUniversallyConvergent) (hτ : τ.IsUniversallyConvergent) :
    SameAction σ τ ↔ σ.ucPerm hσ = τ.ucPerm hτ := by
  rw [sameAction_def]; refine ⟨fun h => inv_injective (Equiv.Perm.ext fun c => ?_), fun h f => ?_⟩
  · by_contra hne; classical
    let f : Config p k L := fun d => if d = (σ.ucPerm hσ)⁻¹ c then some .red else some .blue
    have hc := congrFun (h f) c
    rw [σ.act_eq_permAct_ucPerm hσ, τ.act_eq_permAct_ucPerm hτ, permAct_apply, permAct_apply] at hc
    simp only [f, ↓reduceIte] at hc
    rw [ite_eq_right_iff.mpr fun e => (hne e.symm).elim] at hc; cases hc
  · rw [σ.act_eq_permAct_ucPerm hσ, τ.act_eq_permAct_ucPerm hτ, h]
/-- Two universally convergent basic sequences are `SameAction`-equivalent iff they yield the same
labelling on `idLabelling`. -/
theorem sameAction_iff_act_idLabelling {σ τ : BasicSeq p k L}
    (hσ : σ.IsUniversallyConvergent) (hτ : τ.IsUniversallyConvergent) :
    SameAction σ τ ↔ σ.act idLabelling = τ.act idLabelling := by
  rw [sameAction_iff_ucPerm_eq hσ hτ]
  refine ⟨fun h => by rw [σ.act_eq_permAct_ucPerm hσ, τ.act_eq_permAct_ucPerm hτ, h], fun h => ?_⟩
  suffices hbij : σ.ucBij hσ = τ.ucBij hτ by rw [BasicSeq.ucPerm_def, BasicSeq.ucPerm_def, hbij]
  ext c : 1; have hc := congrFun h c
  rw [σ.act_idLabelling_eq_some_ucBij hσ, τ.act_idLabelling_eq_some_ucBij hτ] at hc
  exact Option.some.inj hc
theorem act_eq_of_sameAction {σ τ : BasicSeq p k L} (hσ : σ.IsUniversallyConvergent)
    (hτ : τ.IsUniversallyConvergent) (h : SameAction σ τ) {X : Type v} (f : Labelling p k L X) :
    σ.act f = τ.act f := by
  rw [σ.act_eq_permAct_ucPerm hσ, τ.act_eq_permAct_ucPerm hτ,
    (sameAction_iff_ucPerm_eq hσ hτ).mp h]

private theorem omegaRepeat_trace_nat {X : Type v} (t : BasicTwist p k L) (f₀ : Labelling p k L X)
    (n : ℕ) : (⟨Ordinal.omega0, fun _ => t⟩ : BasicSeq p k L).trace f₀ (n : Ordinal.{u}) =
      permAct (t.toPerm ^ n) f₀ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add_one, BasicSeq.trace_add_one_of_lt _ f₀ (Ordinal.natCast_lt_omega0 m), ih,
      ← permAct_mul, ← pow_succ']
private theorem omegaRepeat_act_eq_none {X : Type v} (t : BasicTwist p k L)
    (g : Labelling p k L X) (c : Cell p k L) (hne : g (t.toPerm⁻¹ c) ≠ g c) :
    (⟨Ordinal.omega0, fun _ => t⟩ : BasicSeq p k L).act g c = none := by
  let s : BasicSeq p k L := ⟨Ordinal.omega0, fun _ => t⟩
  have hp4 : t.toPerm ^ 4 = 1 := by
    rw [BasicTwist.toPerm_def, ← pow_mul, mul_comm, pow_mul, quarterTurn_pow_four, one_pow]
  rw [s.act_def, s.trace_limit g Ordinal.isSuccLimit_omega0 c, limitCellVal_eq_none_iff]
  intro x α hα; obtain ⟨n₀, rfl⟩ := Ordinal.lt_omega0.mp hα
  have h0 : s.trace g ((4 * n₀ : ℕ) : Ordinal.{u}) c = g c := by
    rw [omegaRepeat_trace_nat, pow_mul, hp4, one_pow, permAct_one]
  have h1 : s.trace g ((4 * n₀ + 1 : ℕ) : Ordinal.{u}) c = g (t.toPerm⁻¹ c) := by
    rw [omegaRepeat_trace_nat, pow_add, pow_mul, hp4, one_pow, one_mul, pow_one, permAct_apply]
  by_cases hx : some x = g c
  · exact ⟨((4 * n₀ + 1 : ℕ) : Ordinal.{u}), Ordinal.natCast_lt_omega0 _,
      Nat.cast_le.mpr (by omega), fun e => hne ((h1.symm.trans e).trans hx)⟩
  · exact ⟨((4 * n₀ : ℕ) : Ordinal.{u}), Ordinal.natCast_lt_omega0 _,
      Nat.cast_le.mpr (by omega), fun e => hx (e.symm.trans h0)⟩
private theorem omegaRepeat_act_idLabelling (t : BasicTwist p k L) (c : Cell p k L)
    [Decidable (t.toPerm c = c)] :
    (⟨Ordinal.omega0, fun _ => t⟩ : BasicSeq p k L).act idLabelling c =
      if t.toPerm c = c then some c else none := by
  split_ifs with hfix
  · rw [BasicSeq.act_eq_of_fixes_cell _ idLabelling c fun _ => hfix, idLabelling_apply]
  · refine omegaRepeat_act_eq_none t idLabelling c fun heq => hfix ?_
    rw [idLabelling_apply, idLabelling_apply] at heq
    simpa using congrArg t.toPerm (Option.some.inj heq).symm

/-- Without universal convergence, agreeing on `idLabelling` does not imply `SameAction`: there
exist non-universally-convergent sequences $\sigma, \tau$ and a configuration $f$ with
$\sigma\,\mathrm{id} = \tau\,\mathrm{id}$ yet $\sigma f \ne \tau f$. -/
theorem exists_not_uc_act_idLabelling_eq_and_not_sameAction [Nonempty L] :
    ∃ (σ τ : BasicSeq p k L) (f : Config p k L),
      ¬ σ.IsUniversallyConvergent ∧ ¬ τ.IsUniversallyConvergent ∧
      σ.act idLabelling = τ.act idLabelling ∧ σ.act f ≠ τ.act f := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty L›; let sl : ExtCoord p L := .inner (.pos r₀)
  let t₁ : BasicTwist p k L := ⟨.z, sl, .one⟩; let t₂ : BasicTwist p k L := ⟨.z, sl, .two⟩
  let σ : BasicSeq p k L := ⟨Ordinal.omega0, fun _ => t₁⟩
  let τ : BasicSeq p k L := ⟨Ordinal.omega0, fun _ => t₂⟩
  have hsq : t₂.toPerm = t₁.toPerm ^ 2 := by simp [t₁, t₂, BasicTwist.toPerm_def, pow_two]
  have hnot_fix₂ : ∀ c : Cell p k L, c.coord .z = sl → t₂.toPerm c ≠ c := fun c hz h2 => by
    rw [t₂.toPerm_apply_of_eq hz] at h2
    have hx : (c.coord .x).IsZero := (ExtCoord.neg_eq_self_iff _).mp
      (by simpa [t₂, pow_succ, Equiv.Perm.mul_apply] using congrFun (congrArg Cell.coord h2) .x)
    have hy : (c.coord .y).IsZero := (ExtCoord.neg_eq_self_iff _).mp
      (by simpa [t₂, pow_succ, Equiv.Perm.mul_apply] using congrFun (congrArg Cell.coord h2) .y)
    have hne_z : ∀ {w : ExtCoord p L}, w.IsZero → ¬ w.IsExtreme := fun hw he => by
      obtain ⟨s, rfl⟩ := (ExtCoord.isExtreme_iff _).mp he; exact ExtCoord.not_isZero_toExtCoord s hw
    have he := c.coord_face_isExtreme; cases hax : c.face.axis <;> rw [hax] at he
    · exact hne_z hx he
    · exact hne_z hy he
    · exact ExtCoord.not_isExtreme_inner _ (hz ▸ he)
  have hfix_iff : ∀ c : Cell p k L, t₁.toPerm c = c ↔ t₂.toPerm c = c := fun c =>
    ⟨fun h1 => by rw [hsq, sq, Equiv.Perm.mul_apply, h1, h1], fun h2 =>
      if hz : c.coord .z = sl then (hnot_fix₂ c hz h2).elim else t₁.toPerm_apply_of_ne hz⟩
  have hid_eq : σ.act idLabelling = τ.act idLabelling := by
    ext c : 1; rw [omegaRepeat_act_idLabelling t₁ c, omegaRepeat_act_idLabelling t₂ c]
    simp only [hfix_iff c]
  let c₀ : Cell p k L := Cell.ofFacePlane (k := k) Face.right (.pos r₀) (.pos r₀)
  have hc₀_z : c₀.coord .z = sl := by
    simpa [c₀, sl] using Cell.ofFacePlane_coord_prev (k := k) Face.right (.pos r₀) (.pos r₀)
  have hc₀_ne : t₁.toPerm c₀ ≠ c₀ := fun h1 => hnot_fix₂ c₀ hc₀_z ((hfix_iff c₀).mp h1)
  have hσ_nuc : ¬ σ.IsUniversallyConvergent := by
    rw [BasicSeq.isUniversallyConvergent_def, Labelling.isLegal_def]; push Not
    exact ⟨c₀, by rw [omegaRepeat_act_idLabelling t₁ c₀,
      ite_eq_right_iff.mpr fun h => (hc₀_ne h).elim]⟩
  have hτ_nuc : ¬ τ.IsUniversallyConvergent := by
    rwa [BasicSeq.isUniversallyConvergent_def, ← hid_eq, ← BasicSeq.isUniversallyConvergent_def]
  let f : Config p k L := fun d => if d = c₀ ∨ d = t₂.toPerm⁻¹ c₀ then some .white else some .red
  have ht₂_sq : t₂.toPerm ^ 2 = 1 := by
    rw [BasicTwist.toPerm_def, ← pow_mul]; exact quarterTurn_pow_four .z sl
  have hτ_f : τ.act f c₀ = some .white := by
    rw [τ.act_def, τ.trace_limit f Ordinal.isSuccLimit_omega0 c₀]
    refine limitCellVal_eq_of_eventually_const _ (Ordinal.natCast_lt_omega0 0)
      (some CubeColor.white) fun ξ hξ _ => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ; rw [omegaRepeat_trace_nat t₂ f n, permAct_apply]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : t₂.toPerm ^ (m + m) = 1 := by rw [← two_mul, pow_mul, ht₂_sq, one_pow]
      simp [hp, f]
    · have hp : t₂.toPerm ^ (2 * m + 1) = t₂.toPerm := by
        rw [pow_add, pow_mul, ht₂_sq, one_pow, one_mul, pow_one]
      simp [hp, f]
  have hσ_f : σ.act f c₀ = none := by
    refine omegaRepeat_act_eq_none t₁ f c₀ ?_
    have hne₁ : t₁.toPerm⁻¹ c₀ ≠ c₀ := fun e => hc₀_ne (by simpa using congrArg t₁.toPerm e.symm)
    have hne₂ : t₁.toPerm⁻¹ c₀ ≠ t₂.toPerm⁻¹ c₀ := fun heq => by
      rw [hsq, sq, mul_inv_rev, Equiv.Perm.mul_apply] at heq
      exact hne₁ (t₁.toPerm⁻¹.injective heq).symm
    have hf₁ : f (t₁.toPerm⁻¹ c₀) = some .red :=
      ite_eq_right_iff.mpr fun h => h.elim (fun e => (hne₁ e).elim) (fun e => (hne₂ e).elim)
    rw [hf₁, (by simp [f] : f c₀ = some .white)]; decide
  exact ⟨σ, τ, f, hσ_nuc, hτ_nuc, hid_eq, fun heq => by
    have hc := congrFun heq c₀; rw [hσ_f, hτ_f] at hc; cases hc⟩

/-! ### Part 7: Closure of $\mathbf{uc}_L$ under `SameAction` -/
/-- The universally convergent sequences $\mathbf{uc}_L$ are closed under `SameAction` ($\sim$). -/
theorem BasicSeq.IsUniversallyConvergent.of_sameAction {σ τ : BasicSeq p k L}
    (hσ : σ.IsUniversallyConvergent) (h : SameAction σ τ) : τ.IsUniversallyConvergent := by
  by_contra hnot
  let P : Ordinal.{u} → Prop := fun β => β ≤ τ.len → (τ.trace idLabelling β).IsLegal
  have hPs : ∀ ξ, P ξ → P (ξ + 1) := fun ξ hξ hξ1 => by
    have hlt : ξ < τ.len := (ord_lt_add_one ξ).trans_le hξ1
    rw [τ.trace_add_one_of_lt idLabelling hlt, isLegal_permAct_iff]; exact hξ hlt.le
  obtain ⟨θ, hθ_le, hl, hθ_not, hlt⟩ := exists_min_limit_not P (fun _ => by simp) hPs
    (θ₀ := τ.len) fun hp =>
      hnot (τ.isUniversallyConvergent_def.mpr ((τ.act_def idLabelling).symm ▸ hp le_rfl))
  have hθ_ill : ¬ (τ.trace idLabelling θ).IsLegal := fun hleg => hθ_not fun _ => hleg
  have hlt_uc : ∀ η (hη : η < θ), (τ.take η (hη.le.trans hθ_le)).IsUniversallyConvergent :=
    fun η hη => (τ.take η _).isUniversallyConvergent_def.mpr
      ((τ.act_take idLabelling (hη.le.trans hθ_le)).symm ▸ hlt η hη (hη.le.trans hθ_le))
  rw [Labelling.isLegal_def] at hθ_ill; push Not at hθ_ill; obtain ⟨c, hc_none⟩ := hθ_ill
  let F : ∀ η < θ, Cell p k L := fun η hη => (τ.take η (hη.le.trans hθ_le)).ucBij (hlt_uc η hη) c
  have hF_trace : ∀ η (hη : η < θ), τ.trace idLabelling η c = some (F η hη) := fun η hη =>
    trace_idLabelling_eq_some_ucBij_take τ (hη.le.trans hθ_le) (hlt_uc η hη) c
  have hF_mem : ∀ η (hη : η < θ), F η hη ∈ clusterSet c := fun η hη =>
    (τ.take η (hη.le.trans hθ_le)).ucBij_mem_clusterSet (hlt_uc η hη) c
  obtain ⟨d, _, hd_cof⟩ := cofinal_pigeonhole_of_finite (finite_clusterSet c) hl.bot_lt
    (fun ξ x => ∃ hξ : ξ < θ, F ξ hξ = x) fun α hα => ⟨α, hα, le_rfl, F α hα, hF_mem α hα, hα, rfl⟩
  have hnone_d : ∀ α < θ, ∃ ξ, ∃ hξ : ξ < θ, α ≤ ξ ∧ F ξ hξ ≠ d := by
    rw [τ.trace_limit idLabelling hl c, limitCellVal_eq_none_iff] at hc_none
    intro α hα; obtain ⟨ξ, hξ, hαξ, hne⟩ := hc_none d α hα
    exact ⟨ξ, hξ, hαξ, fun heq => hne ((hF_trace ξ hξ).trans (congrArg some heq))⟩
  obtain ⟨d', hd'_diff, hd'_cof⟩ := cofinal_pigeonhole_of_finite
    ((finite_clusterSet c).subset fun _ hx => hx.1 : (clusterSet c \ {d}).Finite) hl.bot_lt
    (fun ξ x => ∃ hξ : ξ < θ, F ξ hξ = x) fun α hα => by
      obtain ⟨ξ, hξ, hαξ, hne⟩ := hnone_d α hα
      exact ⟨ξ, hξ, hαξ, F ξ hξ, ⟨hF_mem ξ hξ, hne⟩, hξ, rfl⟩
  classical
  let g₀ : Config p k L := fun x => if x = d then some .red else some .blue
  have hg₀_leg : g₀.IsLegal :=
    (Labelling.isLegal_def g₀).mpr fun x => by by_cases hx : x = d <;> simp [g₀, hx]
  have hg_trace : ∀ η (hη : η < θ), τ.trace g₀ η c = g₀ (F η hη) := fun η hη => by
    rw [← τ.act_take g₀ (hη.le.trans hθ_le),
      (τ.take η (hη.le.trans hθ_le)).act_eq_permAct_ucPerm (hlt_uc η hη) g₀,
      permAct_apply, BasicSeq.ucPerm_inv]
  have hg_none : τ.trace g₀ θ c = none := by
    rw [τ.trace_limit g₀ hl c, limitCellVal_eq_none_iff]; intro col α hα
    by_cases hcol : col = .red
    · subst hcol; obtain ⟨ξ, hξ, hαξ, _, hF⟩ := hd'_cof α hα
      have hne_d' : d' ≠ d := Set.notMem_singleton_iff.mp hd'_diff.2
      refine ⟨ξ, hξ, hαξ, ?_⟩
      rw [hg_trace ξ hξ, hF]; simp only [g₀, ite_eq_right_iff.mpr fun e => (hne_d' e).elim]; decide
    · obtain ⟨ξ, hξ, hαξ, _, hF⟩ := hd_cof α hα; refine ⟨ξ, hξ, hαξ, ?_⟩
      rw [hg_trace ξ hξ, hF]; simp only [g₀, ↓reduceIte, ne_eq, Option.some.injEq]
      exact Ne.symm hcol
  have hσ_leg : (σ.act g₀).IsLegal := (σ.isConvergentOver_def g₀).mp (hσ.isConvergentOver hg₀_leg)
  rw [(sameAction_def σ τ).mp h g₀] at hσ_leg
  exact (Labelling.isLegal_def _).mp (((τ.isConvergentOver_def g₀).mpr hσ_leg).trace_isLegal hθ_le)
    c hg_none

/-! ### Part 8: The Group $\mathrm{UC}_L$ and Uniform $S_{24}$ Exponent Bound -/
/-- Least common multiple of the element orders of the symmetric group $S_{24}$. -/
noncomputable irreducible_def s24Exponent : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin 24))).lcm orderOf
theorem s24Exponent_pos : 0 < s24Exponent := by
  refine Nat.pos_of_ne_zero fun h0 => ?_; rw [s24Exponent_def, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨π, _, hπ⟩ := h0; exact (orderOf_pos π).ne' hπ
theorem orderOf_perm_dvd_s24Exponent {α : Type*} [Finite α] (hcard : Nat.card α ≤ 24)
    (π : Equiv.Perm α) : orderOf π ∣ s24Exponent := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hfc : Fintype.card α ≤ 24 := by rwa [← Nat.card_eq_fintype_card]
  let emb : α ↪ Fin 24 := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb hfc)
  rw [← orderOf_injective (Equiv.Perm.viaEmbeddingHom emb)
    (Equiv.Perm.viaEmbeddingHom_injective emb) π, s24Exponent_def]
  exact Finset.dvd_lcm (Finset.mem_univ _)
theorem perm_pow_s24Exponent_eq_one {α : Type*} [Finite α] (hcard : Nat.card α ≤ 24)
    (π : Equiv.Perm α) : π ^ s24Exponent = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_perm_dvd_s24Exponent hcard π)
@[simp] theorem BasicSeq.ucPerm_pow_s24Exponent (s : BasicSeq p k L)
    (hs : s.IsUniversallyConvergent) : (s.ucPerm hs) ^ s24Exponent = 1 := by
  ext c : 1; have : Finite (clusterSet c) := finite_clusterSet c
  have hiff : ∀ x : Cell p k L, s.ucPerm hs x ∈ clusterSet c ↔ x ∈ clusterSet c := fun x =>
    ⟨fun hx => (clusterSet_eq_iff.mpr hx) ▸
      (by simpa [BasicSeq.ucPerm] using s.ucBij_mem_clusterSet hs (s.ucPerm hs x)),
     fun hx => (clusterSet_eq_iff.mpr hx) ▸ s.ucPerm_mem_clusterSet hs x⟩
  let πc : Equiv.Perm (clusterSet c) := (s.ucPerm hs).subtypePerm hiff
  have hsc : Function.Semiconj Subtype.val πc (s.ucPerm hs) := fun _ => rfl
  have hit := (hsc.iterate_right s24Exponent ⟨c, self_mem_clusterSet c⟩).symm
  rwa [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow,
    perm_pow_s24Exponent_eq_one (natCard_clusterSet_le c) πc] at hit
theorem BasicSeq.IsUniversallyConvergent.pow {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) (n : ℕ) : (s ^ n).IsUniversallyConvergent :=
  (ucSubmonoid p k L).pow_mem hs n
theorem BasicSeq.ucPerm_pow (s : BasicSeq p k L) (hs : s.IsUniversallyConvergent) (n : ℕ) :
    (s ^ n).ucPerm (hs.pow n) = (s.ucPerm hs) ^ n := by
  have hact : (s ^ n).act idLabelling = permAct ((s.ucPerm hs) ^ n) idLabelling := by
    induction n with
    | zero => simp
    | succ _ ih =>
      rw [pow_succ', BasicSeq.act_mul, ih, s.act_eq_permAct_ucPerm hs, ← permAct_mul, ← pow_succ']
  refine inv_injective (Equiv.Perm.ext fun c => ?_); have hc := congrFun hact c
  rw [(s ^ n).act_idLabelling_eq_some_ucBij (hs.pow n), permAct_apply, idLabelling_apply,
    ← BasicSeq.ucPerm_inv] at hc; exact Option.some.inj hc
theorem BasicSeq.sameAction_pow_s24Exponent_one {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) : SameAction (s ^ s24Exponent) 1 := by
  rw [sameAction_iff_ucPerm_eq (hs.pow s24Exponent) BasicSeq.isUniversallyConvergent_one,
    s.ucPerm_pow hs s24Exponent, s.ucPerm_pow_s24Exponent hs, BasicSeq.ucPerm_one]
theorem BasicSeq.sameAction_pow_pred_s24Exponent_mul {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) : SameAction (s ^ (s24Exponent - 1) * s) 1 := by
  rw [← pow_succ, Nat.sub_add_cancel s24Exponent_pos]; exact sameAction_pow_s24Exponent_one hs
theorem BasicSeq.sameAction_mul_pow_pred_s24Exponent {s : BasicSeq p k L}
    (hs : s.IsUniversallyConvergent) : SameAction (s * s ^ (s24Exponent - 1)) 1 := by
  rw [← pow_succ', Nat.sub_add_cancel s24Exponent_pos]; exact sameAction_pow_s24Exponent_one hs

/-- Multiplicative congruence on `ucSubmonoid p k L` induced by `SameAction`. -/
noncomputable def ucSameActionCon (p : Parity) (k : CubeKind) (L : Type u) :
    Con (ucSubmonoid p k L) := (sameActionCon p k L).comap Subtype.val fun _ _ => rfl
@[simp] theorem ucSameActionCon_rel {a b : ucSubmonoid p k L} :
    ucSameActionCon p k L a b ↔ SameAction a.1 b.1 := by rfl
/-- The universally convergent Rubik's cube group $\mathrm{UC}_L = \mathbf{uc}_L / {\sim}$. -/
abbrev UCL (p : Parity) (k : CubeKind) (L : Type u) : Type (u + 1) :=
  (ucSameActionCon p k L).Quotient
namespace UCL
/-- Quotient projection $\mathbf{uc}_L \to \mathrm{UC}_L$ as a monoid homomorphism. -/
noncomputable def mkHom : ucSubmonoid p k L →* UCL p k L := (ucSameActionCon p k L).mk'
/-- Group structure on $\mathrm{UC}_L = \mathbf{uc}_L / {\sim}$, with inverse given by the
$(\mathrm{s24Exponent} - 1)$-fold power. -/
noncomputable instance instGroup : Group (UCL p k L) where
  __ := (inferInstance : Monoid (UCL p k L))
  inv := Quotient.lift (fun a : ucSubmonoid p k L => mkHom (a ^ (s24Exponent - 1))) fun _ _ h => by
    rw [map_pow, map_pow]; exact congrArg (· ^ _) ((Con.eq (ucSameActionCon p k L)).mpr h)
  inv_mul_cancel q := by
    induction q using Con.induction_on with | H a =>
    change mkHom (a ^ (s24Exponent - 1)) * mkHom a = 1; rw [← map_mul, ← map_one mkHom]
    exact (Con.eq _).mpr
      (ucSameActionCon_rel.mpr (BasicSeq.sameAction_pow_pred_s24Exponent_mul a.2))
@[simp] theorem pow_s24Exponent_eq_one (g : UCL p k L) : g ^ s24Exponent = 1 := by
  induction g using Con.induction_on with | H a =>
  change (mkHom a) ^ s24Exponent = 1; rw [← map_pow, ← map_one mkHom]
  exact (Con.eq _).mpr (ucSameActionCon_rel.mpr (BasicSeq.sameAction_pow_s24Exponent_one a.2))
theorem orderOf_dvd_s24Exponent (g : UCL p k L) : orderOf g ∣ s24Exponent :=
  orderOf_dvd_iff_pow_eq_one.mpr (pow_s24Exponent_eq_one g)
/-- Every element of $\mathrm{UC}_L$ has finite order bounded above by `s24Exponent`. -/
theorem orderOf_le_s24Exponent (g : UCL p k L) : orderOf g ≤ s24Exponent :=
  Nat.le_of_dvd s24Exponent_pos (orderOf_dvd_s24Exponent g)
/-- Faithful group homomorphism $\mathrm{UC}_L \to \mathrm{Perm}(\mathrm{Cell})$. -/
noncomputable def toPermHom : UCL p k L →* Equiv.Perm (Cell p k L) :=
  (ucSameActionCon p k L).lift ucPermHom fun a b hab =>
    (sameAction_iff_ucPerm_eq a.2 b.2).mp (ucSameActionCon_rel.mp hab)
theorem toPermHom_injective : Function.Injective (toPermHom (p := p) (k := k) (L := L)) := by
  intro q₁ q₂ h; induction q₁ using Con.induction_on with | H a =>
  induction q₂ using Con.induction_on with | H b =>
  exact (Con.eq _).mpr (ucSameActionCon_rel.mpr ((sameAction_iff_ucPerm_eq a.2 b.2).mpr h))
/-- Canonical injective monoid homomorphism embedding $\mathrm{UC}_L$ into
$\mathbf{m}_L / {\sim}$. -/
noncomputable def toCubeMonoidQuot : UCL p k L →* CubeMonoidQuot p k L :=
  (ucSameActionCon p k L).lift ((sameActionCon p k L).mk'.comp (ucSubmonoid p k L).subtype)
    fun _ _ hab => (Con.eq (sameActionCon p k L)).mpr (ucSameActionCon_rel.mp hab)
theorem toCubeMonoidQuot_injective :
    Function.Injective (toCubeMonoidQuot (p := p) (k := k) (L := L)) := by
  intro q₁ q₂ h; induction q₁ using Con.induction_on; induction q₂ using Con.induction_on
  exact (Con.eq _).mpr (ucSameActionCon_rel.mpr ((Con.eq (sameActionCon p k L)).mp h))
end UCL

/-- Canonical injective group homomorphism embedding the finite cube group $G_L$ into
$\mathrm{UC}_L$. -/
noncomputable def FinCubeGroup.toUCL : FinCubeGroup p k L →* UCL p k L where
  toFun := Quotient.lift
    (fun l => UCL.mkHom ⟨BasicSeq.ofList l,
      (BasicSeq.isTwistFinite_ofList l).isUniversallyConvergent⟩)
    fun _ _ h => (Con.eq (ucSameActionCon p k L)).mpr (ucSameActionCon_rel.mpr h)
  map_one' := (congrArg UCL.mkHom (Subtype.ext (by simp [BasicSeq.one_def]))).trans (map_one _)
  map_mul' q₂ q₁ := by
    induction q₂ using Quotient.ind; induction q₁ using Quotient.ind
    exact (congrArg UCL.mkHom (Subtype.ext (by simp [BasicSeq.mul_def]))).trans (map_mul _ _ _)
theorem FinCubeGroup.toUCL_injective :
    Function.Injective (FinCubeGroup.toUCL (p := p) (k := k) (L := L)) := by
  intro q₁ q₂ h; induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
  exact Quotient.sound (ucSameActionCon_rel.mp ((Con.eq (ucSameActionCon p k L)).mp h))
@[simp] theorem UCL.toCubeMonoidQuot_comp_toUCL :
    (UCL.toCubeMonoidQuot (p := p) (k := k) (L := L)).comp FinCubeGroup.toUCL =
      FinCubeGroup.toCubeMonoidQuot := by ext q; induction q using Quotient.ind; rfl
end Papers.arxiv_2502_01650
