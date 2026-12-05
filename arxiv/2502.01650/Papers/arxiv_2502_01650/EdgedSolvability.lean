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

public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2502_01650.UniversalConvergence
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic
import all Papers.arxiv_2502_01650.TransfiniteSeq

/-!
# Infinitary Rubik's Cubes: Solvability and God's Number for the Edged Cube

Color-coupling uniqueness for coupled edge pairs and mutually adjacent corner triples on legal
accessible configurations of the edged infinitary Rubik's cube $\bar{\mathcal{Q}}_L$, equivalence
between convergence over $f_{\mathrm{solved}}$, universal convergence, and twist-finiteness on
edged cubes, the group isomorphism between $f_{\mathrm{solved}}$-convergent sequences modulo
`SameAction` and $\mathrm{UC}_L$, solvability in principle of every legal accessible edged
configuration, and the $\omega_{\alpha + 1}$ upper bound on God's number under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2502_01650.BasicTwist.areCoupledEdgeCells_toPerm_iff`,
  `Papers.arxiv_2502_01650.BasicTwist.toPerm_coupledEdgePartner`,
  `Papers.arxiv_2502_01650.BasicTwist.areMutuallyAdjacentCorners_toPerm_iff`: preservation of
  coupled edge pairs and mutually adjacent corner triples under basic twists.
* `Papers.arxiv_2502_01650.lemma_color_coupling_edges`,
  `Papers.arxiv_2502_01650.lemma_color_coupling_corners`,
  `Papers.arxiv_2502_01650.lemma_color_coupling`: color-coupling uniqueness on legal accessible
  edged configurations.
* `Papers.arxiv_2502_01650.isTwistFinite_of_isConvergentOver_fSolved_edged`,
  `Papers.arxiv_2502_01650.lemma_edged_convergence`: coincidence of $f_{\mathrm{solved}}$
  convergence, universal convergence, and twist-finiteness on edged cubes.
* `Papers.arxiv_2502_01650.edgedConvSubmonoid`, `Papers.arxiv_2502_01650.EdgedConvQuot`,
  `Papers.arxiv_2502_01650.thm_edged_group`, `Papers.arxiv_2502_01650.edged_scramble_solvable`,
  `Papers.arxiv_2502_01650.isSolvable_of_isAccessible_edged`: group structure and solvability in
  $\theta \cdot (k - 1)$ moves.
* `Papers.arxiv_2502_01650.BasicSeq.IsTwistFinite.len_lt_succ_ord`,
  `Papers.arxiv_2502_01650.exists_isTwistFinite_of_lt_succ_ord`,
  `Papers.arxiv_2502_01650.shortestSolveLen_lt_succ_ord_edged`,
  `Papers.arxiv_2502_01650.godsNumber_edged_le_succ_ord`,
  `Papers.arxiv_2502_01650.cor_edged_godsNumber`,
  `Papers.arxiv_2502_01650.cor_edgedCube_godsNumber`: twist-finite length bounds and God's number
  upper bound $\omega_{\alpha + 1}$ for $\bar{\mathcal{Q}}_L$.

## Source correspondence
* `sec:edged_solvable` (`arXiv:2502.01650v1`, Section 4, lines 257–311):
  `lemma:color_coupling` (lines 261–268), `lemma:edged_convergence` (lines 272–289),
  `thm:edged_group` (lines 291–298), and `cor:edged_GN` (lines 302–310).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2502_01650
open Cardinal
universe u
variable {p : Parity} {k : CubeKind} {L : Type u}

/-! ### 1. Coupled-Edge and Corner Preservation Under Basic Twists -/
private theorem rotCell_pow_coord_eq {i : Axis} {n : ℕ} {c c' : Cell p k L}
    (h : c.coord = c'.coord) : (((rotCell i) ^ n) c).coord = (((rotCell i) ^ n) c').coord := by
  induction n with
  | zero => simpa using h
  | succ _ ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rotCell_coord, rotCell_coord, ih]
@[simp] theorem BasicTwist.isEdge_toPerm_iff (t : BasicTwist p k L) (c : Cell p k L) :
    (t.toPerm c).IsEdge ↔ c.IsEdge := by
  by_cases h : c.coord t.axis = t.slice
  · rw [t.toPerm_apply_of_eq h]
    cases t.power <;>
      simp [pow_succ, Equiv.Perm.mul_apply, ← axisOctaRot_smul_cell]
  · rw [t.toPerm_apply_of_ne h]
@[simp] theorem BasicTwist.isCorner_toPerm_iff (t : BasicTwist p k L) (c : Cell p k L) :
    (t.toPerm c).IsCorner ↔ c.IsCorner := by
  by_cases h : c.coord t.axis = t.slice
  · rw [t.toPerm_apply_of_eq h]
    cases t.power <;>
      simp [pow_succ, Equiv.Perm.mul_apply, ← axisOctaRot_smul_cell]
  · rw [t.toPerm_apply_of_ne h]
/-- Basic twists preserve equality of ambient cell coordinates. -/
@[simp] theorem BasicTwist.toPerm_coord_eq_iff (t : BasicTwist p k L) {c c' : Cell p k L} :
    (t.toPerm c).coord = (t.toPerm c').coord ↔ c.coord = c'.coord := by
  have fwd : ∀ (u : BasicTwist p k L) {d d' : Cell p k L},
      d.coord = d'.coord → (u.toPerm d).coord = (u.toPerm d').coord := fun u d d' hd ↦ by
    by_cases h : d.coord u.axis = u.slice
    · rw [u.toPerm_apply_of_eq h, u.toPerm_apply_of_eq (hd ▸ h)]; exact rotCell_pow_coord_eq hd
    · rw [u.toPerm_apply_of_ne h, u.toPerm_apply_of_ne (hd ▸ h), hd]
  exact ⟨fun h ↦ by simpa [t.toPerm_inv] using fwd t.inv h, fwd t⟩
/-- Every basic twist preserves the coupled-edge relation `AreCoupledEdgeCells`. -/
@[simp] theorem BasicTwist.areCoupledEdgeCells_toPerm_iff (t : BasicTwist p .edged L)
    (c c' : Cell p .edged L) :
    AreCoupledEdgeCells (t.toPerm c) (t.toPerm c') ↔ AreCoupledEdgeCells c c' := by
  simp [areCoupledEdgeCells_def, t.toPerm.injective.eq_iff]
/-- Every basic twist commutes with `Cell.coupledEdgePartner`. -/
@[simp] theorem BasicTwist.toPerm_coupledEdgePartner (t : BasicTwist p .edged L)
    (c : Cell p .edged L) : t.toPerm c.coupledEdgePartner = (t.toPerm c).coupledEdgePartner := by
  by_cases hc : c.IsEdge
  · exact Cell.eq_coupledEdgePartner_of_coupled
      ((t.areCoupledEdgeCells_toPerm_iff c c.coupledEdgePartner).mpr
        (Cell.areCoupledEdgeCells_coupledEdgePartner hc))
  · have htc : ¬ (t.toPerm c).IsEdge := by simpa using hc
    rw [Cell.coupledEdgePartner_of_not_isEdge hc, Cell.coupledEdgePartner_of_not_isEdge htc]
/-- Every basic twist preserves `AreMutuallyAdjacentCorners`. -/
@[simp] theorem BasicTwist.areMutuallyAdjacentCorners_toPerm_iff (t : BasicTwist p .edged L)
    (c c' c'' : Cell p .edged L) :
    AreMutuallyAdjacentCorners (t.toPerm c) (t.toPerm c') (t.toPerm c'') ↔
      AreMutuallyAdjacentCorners c c' c'' := by
  simp [areMutuallyAdjacentCorners_def, t.toPerm.injective.eq_iff]

/-! ### 2. Color-Coupling Uniqueness on Legal Accessible Configurations -/
private theorem octaRot_eq_one_of_fixes_two (g : OctaRot) (a₁ a₂ : Axis) (hne : a₁ ≠ a₂)
    (hp₁ : g.perm a₁ = a₁) (hp₂ : g.perm a₂ = a₂)
    (hf₁ : g.flip a₁ = .pos) (hf₂ : g.flip a₂ = .pos) : g = 1 := by revert g a₁ a₂; decide
private theorem sign_eq_pos_of_mul_self_right {s t : Sign} (h : s.mul t = t) : s = .pos := by
  cases s <;> cases t <;> simp_all
private theorem face_axis_ne_of_coord_eq_of_ne {c₁ c₂ : Cell p k L}
    (hcoord : c₁.coord = c₂.coord) (hne : c₁ ≠ c₂) : c₁.face.axis ≠ c₂.face.axis := fun hax ↦
  hne <| Cell.ext hcoord <| Face.ext hax <| Sign.toExtCoord_injective (p := p) (L := L) <| by
    rw [← c₁.coord_face, hcoord, hax, c₂.coord_face]
private theorem coupledEdge_fSolved_unique {c₁ c₁' c₂ c₂' : Cell p .edged L}
    (h₁ : AreCoupledEdgeCells c₁ c₁') (h₂ : AreCoupledEdgeCells c₂ c₂')
    (hcl : c₂ ∈ clusterSet c₁) (hf : fSolved c₁ = fSolved c₂)
    (hf' : fSolved c₁' = fSolved c₂') : c₁ = c₂ ∧ c₁' = c₂' := by
  have hface : c₁.face = c₂.face := by simpa using hf
  have hface' : c₁'.face = c₂'.face := by simpa using hf'
  obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hcl
  have hp₁ : g.perm c₁.face.axis = c₁.face.axis := by simpa using congrArg Face.axis hface.symm
  have hfl₁ : g.flip c₁.face.axis = .pos := by
    have hs := congrArg Face.sign hface.symm
    simp only [OctaRot.smul_cell_face, OctaRot.actFace_sign, hp₁] at hs
    exact sign_eq_pos_of_mul_self_right hs
  have ha_ne : c₁.face.axis ≠ c₁'.face.axis := face_axis_ne_of_coord_eq_of_ne h₁.2.2.1 h₁.2.2.2
  have hc₁_a₂ : c₁.coord c₁'.face.axis = c₁'.face.sign.toExtCoord := h₁.2.2.1 ▸ c₁'.coord_face
  have hc₂_a₂ : (g • c₁).coord c₁'.face.axis = c₁'.face.sign.toExtCoord := by
    rw [h₂.2.2.1]; simpa [← hface'] using c₂'.coord_face
  obtain ⟨j, hj, _⟩ := (Cell.isEdge_iff_existsUnique_inner c₁).mp h₁.1
  have hj_ne_inv : g.perm⁻¹ c₁'.face.axis ≠ j := fun heq ↦ by
    have hext : ((g • c₁).coord c₁'.face.axis).IsExtreme :=
      hc₂_a₂ ▸ ExtCoord.isExtreme_toExtCoord _
    simp only [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, heq,
      ExtCoord.isExtreme_actNeg_iff] at hext
    exact (ExtCoord.not_isExtreme_iff_isInner _).mpr hj hext
  have ha₁_ne_inv : g.perm⁻¹ c₁'.face.axis ≠ c₁.face.axis := fun heq ↦ by
    have hperm := congrArg g.perm heq
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hp₁] at hperm; exact ha_ne hperm.symm
  have hj_ne_a₁ : j ≠ c₁.face.axis := fun e ↦ c₁.coord_face_not_isInner (e ▸ hj)
  have hj_ne_a₂ : j ≠ c₁'.face.axis := by
    rintro rfl; exact (ExtCoord.not_isInner_toExtCoord c₁'.face.sign) (hc₁_a₂ ▸ hj)
  have hinv_a₂ : g.perm⁻¹ c₁'.face.axis = c₁'.face.axis := by
    generalize hk : g.perm⁻¹ c₁'.face.axis = k at hj_ne_inv ha₁_ne_inv
    revert ha_ne hj_ne_a₁ hj_ne_a₂ hj_ne_inv ha₁_ne_inv
    cases k <;> cases c₁.face.axis <;> cases c₁'.face.axis <;> cases j <;> decide
  have hp₂ : g.perm c₁'.face.axis = c₁'.face.axis := by simpa using (congrArg g.perm hinv_a₂).symm
  have hfl₂ : g.flip c₁'.face.axis = .pos := by
    have hcoord := hc₂_a₂
    simp only [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, hinv_a₂, hc₁_a₂,
      ExtCoord.actNeg_toExtCoord, Sign.toExtCoord_inj] at hcoord
    exact sign_eq_pos_of_mul_self_right hcoord
  have hg1 := octaRot_eq_one_of_fixes_two g c₁.face.axis c₁'.face.axis ha_ne hp₁ hp₂ hfl₁ hfl₂
  rw [hg1, one_smul] at h₂ ⊢
  exact ⟨rfl, (Cell.eq_coupledEdgePartner_of_coupled h₁).trans
    (Cell.eq_coupledEdgePartner_of_coupled h₂).symm⟩
private theorem mutuallyAdjacentCorners_fSolved_unique
    {c₁ c₁' c₁'' c₂ c₂' c₂'' : Cell p .edged L}
    (h₁ : AreMutuallyAdjacentCorners c₁ c₁' c₁'') (h₂ : AreMutuallyAdjacentCorners c₂ c₂' c₂'')
    (hf : fSolved c₁ = fSolved c₂) (hf' : fSolved c₁' = fSolved c₂')
    (hf'' : fSolved c₁'' = fSolved c₂'') : c₁ = c₂ ∧ c₁' = c₂' ∧ c₁'' = c₂'' := by
  have hface : c₁.face = c₂.face := by simpa using hf
  have hface' : c₁'.face = c₂'.face := by simpa using hf'
  have hface'' : c₁''.face = c₂''.face := by simpa using hf''
  rcases h₁ with ⟨_, _, _, hc12, hc23, hne12, hne23, hne13⟩
  rcases h₂ with ⟨_, _, _, hd12, hd23, _, _, _⟩
  have hax12 := face_axis_ne_of_coord_eq_of_ne hc12 hne12
  have hax23 := face_axis_ne_of_coord_eq_of_ne hc23 hne23
  have hax13 := face_axis_ne_of_coord_eq_of_ne (hc12.trans hc23) hne13
  have hcoord : c₁.coord = c₂.coord := by
    ext i
    have hcov : i = c₁.face.axis ∨ i = c₁'.face.axis ∨ i = c₁''.face.axis := by
      cases i <;> cases h_a : c₁.face.axis <;> cases h_b : c₁'.face.axis <;>
        cases h_c : c₁''.face.axis <;> simp_all
    rcases hcov with rfl | rfl | rfl
    · rw [c₁.coord_face, hface, ← c₂.coord_face]
    · rw [hc12, c₁'.coord_face, hd12, hface', ← c₂'.coord_face]
    · rw [hc12, hc23, c₁''.coord_face, hd12, hd23, hface'', ← c₂''.coord_face]
  exact ⟨Cell.ext hcoord hface, Cell.ext (hc12.symm.trans (hcoord.trans hd12)) hface',
    Cell.ext ((hc12.trans hc23).symm.trans (hcoord.trans (hd12.trans hd23))) hface''⟩
private theorem ord_lt_add_one (a : Ordinal.{u}) : a < a + 1 := by simp
private theorem ord_add_one_lt_of_isSuccLimit {l ξ : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (hξ : ξ < l) : ξ + 1 < l := Order.succ_eq_add_one ξ ▸ hl.succ_lt hξ
private def EdgeColorUnique (f : Config p .edged L) : Prop :=
  ∀ c₁ c₁' c₂ c₂' : Cell p .edged L,
    AreCoupledEdgeCells c₁ c₁' → AreCoupledEdgeCells c₂ c₂' → c₂ ∈ clusterSet c₁ →
    f c₁ = f c₂ → f c₁' = f c₂' → c₁ = c₂ ∧ c₁' = c₂'
private def CornerColorUnique (f : Config p .edged L) : Prop :=
  ∀ c₁ c₁' c₁'' c₂ c₂' c₂'' : Cell p .edged L,
    AreMutuallyAdjacentCorners c₁ c₁' c₁'' → AreMutuallyAdjacentCorners c₂ c₂' c₂'' →
    f c₁ = f c₂ → f c₁' = f c₂' → f c₁'' = f c₂'' → c₁ = c₂ ∧ c₁' = c₂' ∧ c₁'' = c₂''
private theorem edgeColorUnique_permAct (t : BasicTwist p .edged L) {f : Config p .edged L}
    (hf : EdgeColorUnique f) : EdgeColorUnique (permAct t.toPerm f) := by
  intro c₁ c₁' c₂ c₂' h₁ h₂ hcl heq heq'
  have hcl' : t.inv.toPerm c₂ ∈ clusterSet (t.inv.toPerm c₁) := by
    rw [t.inv.clusterSet_toPerm, ← clusterSet_eq_iff.mpr hcl]; exact t.inv.toPerm_mem_clusterSet c₂
  obtain ⟨e₁, e₂⟩ := hf _ _ _ _ ((t.inv.areCoupledEdgeCells_toPerm_iff c₁ c₁').mpr h₁)
    ((t.inv.areCoupledEdgeCells_toPerm_iff c₂ c₂').mpr h₂) hcl'
    (by simpa [permAct_apply, t.toPerm_inv] using heq)
    (by simpa [permAct_apply, t.toPerm_inv] using heq')
  exact ⟨t.inv.toPerm.injective e₁, t.inv.toPerm.injective e₂⟩
private theorem cornerColorUnique_permAct (t : BasicTwist p .edged L) {f : Config p .edged L}
    (hf : CornerColorUnique f) : CornerColorUnique (permAct t.toPerm f) := by
  intro c₁ c₁' c₁'' c₂ c₂' c₂'' h₁ h₂ heq heq' heq''
  obtain ⟨e₁, e₂, e₃⟩ := hf _ _ _ _ _ _
    ((t.inv.areMutuallyAdjacentCorners_toPerm_iff c₁ c₁' c₁'').mpr h₁)
    ((t.inv.areMutuallyAdjacentCorners_toPerm_iff c₂ c₂' c₂'').mpr h₂)
    (by simpa [permAct_apply, t.toPerm_inv] using heq)
    (by simpa [permAct_apply, t.toPerm_inv] using heq')
    (by simpa [permAct_apply, t.toPerm_inv] using heq'')
  exact ⟨t.inv.toPerm.injective e₁, t.inv.toPerm.injective e₂, t.inv.toPerm.injective e₃⟩
private theorem trace_stabilizes_of_isLegal {s : BasicSeq p .edged L} {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (hleg : (s.trace fSolved l).IsLegal) (c : Cell p .edged L) :
    ∃ α < l, ∀ ξ < l, α ≤ ξ → s.trace fSolved ξ c = s.trace fSolved l c := by
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hleg c)
  have hγ' := hγ; rw [s.trace_limit fSolved hl c, limitCellVal_eq_some_iff] at hγ'
  obtain ⟨α, hα, hstab⟩ := hγ'
  exact ⟨α, hα, fun ξ hξ hαξ ↦ (hstab ξ hξ hαξ).trans hγ.symm⟩
private theorem trace_stabilizes_list {s : BasicSeq p .edged L} {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (hleg : (s.trace fSolved l).IsLegal)
    (cs : List (Cell p .edged L)) :
    ∃ α < l, ∀ ξ < l, α ≤ ξ → ∀ c ∈ cs, s.trace fSolved ξ c = s.trace fSolved l c := by
  induction cs with
  | nil => exact ⟨0, hl.bot_lt, fun _ _ _ _ h ↦ nomatch h⟩
  | cons d ds ih =>
    obtain ⟨α₁, hα₁, hs₁⟩ := trace_stabilizes_of_isLegal hl hleg d
    obtain ⟨α₂, hα₂, hs₂⟩ := ih
    refine ⟨max α₁ α₂, max_lt hα₁ hα₂, fun ξ hξ hle c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hs₁ ξ hξ ((le_max_left α₁ α₂).trans hle)
    · exact hs₂ ξ hξ ((le_max_right α₁ α₂).trans hle) c hmem
private theorem trace_fSolved_color_coupling {s : BasicSeq p .edged L}
    (hs : s.IsConvergentOver fSolved) (η : Ordinal.{u}) :
    η ≤ s.len → EdgeColorUnique (s.trace fSolved η) ∧ CornerColorUnique (s.trace fSolved η) := by
  refine Ordinal.limitRecOn η (fun _ ↦ by
    rw [s.trace_zero]
    exact ⟨fun _ _ _ _ ↦ coupledEdge_fSolved_unique,
      fun _ _ _ _ _ _ ↦ mutuallyAdjacentCorners_fSolved_unique⟩) ?_ ?_
  · intro ζ ih hζ1; have hζ : ζ < s.len := (ord_lt_add_one ζ).trans_le hζ1
    obtain ⟨he, hc⟩ := ih hζ.le; rw [s.trace_add_one_of_lt fSolved hζ]
    exact ⟨edgeColorUnique_permAct _ he, cornerColorUnique_permAct _ hc⟩
  · intro l hl ih hl_le; have hleg := hs.trace_isLegal hl_le
    refine ⟨fun c₁ c₁' c₂ c₂' h₁ h₂ hcl heq heq' ↦ ?_,
      fun c₁ c₁' c₁'' c₂ c₂' c₂'' h₁ h₂ heq heq' heq'' ↦ ?_⟩
    · obtain ⟨α, hα, hst⟩ := trace_stabilizes_list hl hleg [c₁, c₁', c₂, c₂']
      have h := hst α hα le_rfl
      exact (ih α hα (hα.le.trans hl_le)).1 c₁ c₁' c₂ c₂' h₁ h₂ hcl
        (by rw [h c₁ (by simp), h c₂ (by simp), heq])
        (by rw [h c₁' (by simp), h c₂' (by simp), heq'])
    · obtain ⟨α, hα, hst⟩ := trace_stabilizes_list hl hleg [c₁, c₁', c₁'', c₂, c₂', c₂'']
      have h := hst α hα le_rfl
      exact (ih α hα (hα.le.trans hl_le)).2 c₁ c₁' c₁'' c₂ c₂' c₂'' h₁ h₂
        (by rw [h c₁ (by simp), h c₂ (by simp), heq])
        (by rw [h c₁' (by simp), h c₂' (by simp), heq'])
        (by rw [h c₁'' (by simp), h c₂'' (by simp), heq''])
/-- On any legal configuration `f` accessible from $f_{\mathrm{solved}}$ on an edged cube, each
edge cluster contains at most one coupled edge pair carrying any given ordered color pair
$(\gamma, \gamma')$. -/
theorem lemma_color_coupling_edges {f : Config p .edged L}
    (hf_acc : IsAccessible f) (hf_leg : f.IsLegal) {γ γ' : CubeColor}
    {c₁ c₁' c₂ c₂' : Cell p .edged L}
    (h₁ : AreCoupledEdgeCells c₁ c₁') (h₂ : AreCoupledEdgeCells c₂ c₂') (hcl : c₂ ∈ clusterSet c₁)
    (hc₁ : f c₁ = some γ) (hc₁' : f c₁' = some γ')
    (hc₂ : f c₂ = some γ) (hc₂' : f c₂' = some γ') : c₁ = c₂ ∧ c₁' = c₂' := by
  obtain ⟨s, rfl⟩ := hf_acc
  have hs : s.IsConvergentOver fSolved := (s.isConvergentOver_def fSolved).mpr hf_leg
  rw [s.act_def] at hc₁ hc₁' hc₂ hc₂'
  exact (trace_fSolved_color_coupling hs s.len le_rfl).1 c₁ c₁' c₂ c₂' h₁ h₂ hcl
    (hc₁.trans hc₂.symm) (hc₁'.trans hc₂'.symm)
/-- On any legal configuration `f` accessible from $f_{\mathrm{solved}}$ on an edged cube, there is
at most one mutually adjacent corner triple carrying any given ordered color triple
$(\gamma, \gamma', \gamma'')$. -/
theorem lemma_color_coupling_corners {f : Config p .edged L}
    (hf_acc : IsAccessible f) (hf_leg : f.IsLegal) {γ γ' γ'' : CubeColor}
    {c₁ c₁' c₁'' c₂ c₂' c₂'' : Cell p .edged L}
    (h₁ : AreMutuallyAdjacentCorners c₁ c₁' c₁'') (h₂ : AreMutuallyAdjacentCorners c₂ c₂' c₂'')
    (hc₁ : f c₁ = some γ) (hc₁' : f c₁' = some γ') (hc₁'' : f c₁'' = some γ'')
    (hc₂ : f c₂ = some γ) (hc₂' : f c₂' = some γ') (hc₂'' : f c₂'' = some γ'') :
    c₁ = c₂ ∧ c₁' = c₂' ∧ c₁'' = c₂'' := by
  obtain ⟨s, rfl⟩ := hf_acc
  have hs : s.IsConvergentOver fSolved := (s.isConvergentOver_def fSolved).mpr hf_leg
  rw [s.act_def] at hc₁ hc₁' hc₁'' hc₂ hc₂' hc₂''
  exact (trace_fSolved_color_coupling hs s.len le_rfl).2 c₁ c₁' c₁'' c₂ c₂' c₂'' h₁ h₂
    (hc₁.trans hc₂.symm) (hc₁'.trans hc₂'.symm) (hc₁''.trans hc₂''.symm)
/-- Combined color-coupling uniqueness for coupled edge pairs (within each edge cluster) and
mutually adjacent corner triples on any legal configuration accessible from $f_{\mathrm{solved}}$.
-/
theorem lemma_color_coupling {f : Config p .edged L}
    (hf_acc : IsAccessible f) (hf_leg : f.IsLegal) :
    (∀ (γ γ' : CubeColor) (c₁ c₁' c₂ c₂' : Cell p .edged L),
      AreCoupledEdgeCells c₁ c₁' → AreCoupledEdgeCells c₂ c₂' → c₂ ∈ clusterSet c₁ →
      f c₁ = some γ → f c₁' = some γ' → f c₂ = some γ → f c₂' = some γ' →
      c₁ = c₂ ∧ c₁' = c₂') ∧
    (∀ (γ γ' γ'' : CubeColor) (c₁ c₁' c₁'' c₂ c₂' c₂'' : Cell p .edged L),
      AreMutuallyAdjacentCorners c₁ c₁' c₁'' → AreMutuallyAdjacentCorners c₂ c₂' c₂'' →
      f c₁ = some γ → f c₁' = some γ' → f c₁'' = some γ'' →
      f c₂ = some γ → f c₂' = some γ' → f c₂'' = some γ'' →
      c₁ = c₂ ∧ c₁' = c₂' ∧ c₁'' = c₂'') :=
  ⟨fun _ _ _ _ _ _ ↦ lemma_color_coupling_edges hf_acc hf_leg,
   fun _ _ _ _ _ _ _ _ _ ↦ lemma_color_coupling_corners hf_acc hf_leg⟩

/-! ### 3. Equivalence of Convergence Notions on the Edged Cube -/
private theorem exists_limit_unbounded_moves {s : BasicSeq p k L} {t : BasicTwist p k L}
    (hinf : ¬ {i : Set.Iio s.len | s.moves i = t}.Finite) :
    ∃ θ ≤ s.len, Order.IsSuccLimit θ ∧
      ∀ α < θ, ∃ η < θ, α ≤ η ∧ ∃ hη : η < s.len, s.moves ⟨η, hη⟩ = t := by
  let Q : Ordinal.{u} → Prop := fun η ↦ ∃ hη : η < s.len, s.moves ⟨η, hη⟩ = t
  let P : Ordinal.{u} → Prop := fun β ↦ {η : Ordinal.{u} | η < β ∧ Q η}.Finite
  have hP0 : P 0 := Set.finite_empty.subset fun _ ⟨h0, _⟩ ↦ (not_lt_of_ge zero_le h0).elim
  have hPs : ∀ ξ, P ξ → P (ξ + 1) := fun ξ hξ ↦
    (hξ.union (Set.finite_singleton ξ)).subset fun η ⟨h1, h2⟩ ↦
      (eq_or_lt_of_le (Order.le_of_lt_add_one h1)).symm.imp (fun h ↦ ⟨h, h2⟩) id
  have hnot : ¬ P s.len := fun hfin ↦
    hinf ((hfin.preimage Subtype.val_injective.injOn).subset fun i hi ↦ ⟨i.2, i.2, hi⟩)
  let B : Set Ordinal.{u} := {β | ¬ P β}
  have hbb : BddBelow B := ⟨0, fun _ _ ↦ zero_le⟩
  have hθ : sInf B ∈ B := csInf_mem ⟨s.len, hnot⟩
  have hlt : ∀ η < sInf B, P η := fun η hη ↦ by_contra fun h ↦ not_lt_of_ge (csInf_le hbb h) hη
  have hne0 : sInf B ≠ 0 := fun e ↦ hθ (e ▸ hP0)
  have hs_lt : ∀ ξ < sInf B, ξ + 1 < sInf B := fun ξ hξ ↦
    lt_of_le_of_ne (Order.add_one_le_of_lt hξ) fun e ↦ hθ (e ▸ hPs ξ (hlt ξ hξ))
  have hlim : Order.IsSuccLimit (sInf B) := by
    revert hne0 hs_lt
    refine Ordinal.limitRecOn (sInf B) (fun h _ ↦ (h rfl).elim)
      (fun ξ _ _ hs_lt ↦ (lt_irrefl (ξ + 1) (hs_lt ξ (ord_lt_add_one ξ))).elim) fun _ hl _ _ _ ↦ hl
  refine ⟨sInf B, csInf_le hbb hnot, hlim, fun α hα ↦ ?_⟩
  by_contra hall; push Not at hall
  exact hθ ((hlt α hα).subset fun η ⟨h1, hlen, hmov⟩ ↦
    ⟨lt_of_not_ge fun hge ↦ hall η h1 hge hlen hmov, hlen, hmov⟩)
private theorem trace_limit_toPerm_eq_of_unbounded {s : BasicSeq p .edged L}
    {t : BasicTwist p .edged L} {θ : Ordinal.{u}} (hl : Order.IsSuccLimit θ)
    (hleg : (s.trace fSolved θ).IsLegal)
    (hunb : ∀ α < θ, ∃ η < θ, α ≤ η ∧ ∃ hη : η < s.len, s.moves ⟨η, hη⟩ = t)
    (d : Cell p .edged L) : s.trace fSolved θ (t.toPerm d) = s.trace fSolved θ d := by
  obtain ⟨α, hα, hst⟩ := trace_stabilizes_list hl hleg [d, t.toPerm d]
  obtain ⟨η, hη, hαη, hη_len, hmov⟩ := hunb α hα
  have hv₂ := hst (η + 1) (ord_add_one_lt_of_isSuccLimit hl hη)
    (hαη.trans (ord_lt_add_one η).le) (t.toPerm d) (by simp)
  have hinv : t.toPerm⁻¹ (t.toPerm d) = d := t.toPerm.symm_apply_apply d
  have hv₁ : s.trace fSolved (η + 1) (t.toPerm d) = s.trace fSolved θ d := by
    rw [s.trace_add_one_of_lt fSolved hη_len, hmov, permAct_apply, hinv]
    exact hst η hη hαη d (by simp)
  exact hv₂.symm.trans hv₁
private theorem mkEdgedFace_prev_coord_prev (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.prev, .pos⟩ u v).coord ax.prev = .posInf :=
  Cell.mkEdgedFace_coord_axis _ _ _

private theorem mkEdgedFace_prev_coord_self (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.prev, .pos⟩ u v).coord ax = u := by
  have h : (⟨ax.prev, .pos⟩ : Face).axis.next = ax := by cases ax <;> rfl
  simpa [h] using Cell.mkEdgedFace_coord_next ⟨ax.prev, .pos⟩ u v

private theorem mkEdgedFace_prev_coord_next (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.prev, .pos⟩ u v).coord ax.next = v := by
  have h : (⟨ax.prev, .pos⟩ : Face).axis.prev = ax.next := by cases ax <;> rfl
  simpa [h] using Cell.mkEdgedFace_coord_prev ⟨ax.prev, .pos⟩ u v

private theorem mkEdgedFace_next_coord_next (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.next, .pos⟩ u v).coord ax.next = .posInf :=
  Cell.mkEdgedFace_coord_axis _ _ _

private theorem mkEdgedFace_next_coord_prev (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.next, .pos⟩ u v).coord ax.prev = u := by
  have h : (⟨ax.next, .pos⟩ : Face).axis.next = ax.prev := by cases ax <;> rfl
  simpa [h] using Cell.mkEdgedFace_coord_next ⟨ax.next, .pos⟩ u v

private theorem mkEdgedFace_next_coord_self (ax : Axis) (u v : ExtCoord p L) :
    (Cell.mkEdgedFace ⟨ax.next, .pos⟩ u v).coord ax = v := by
  have h : (⟨ax.next, .pos⟩ : Face).axis.prev = ax := by cases ax <;> rfl
  simpa [h] using Cell.mkEdgedFace_coord_prev ⟨ax.next, .pos⟩ u v

private theorem rotCell_pow_face_eq {i : Axis} {n : ℕ} {c : Cell p k L} :
    (((rotCell i) ^ n) c).face = (rotFace i)^[n] c.face := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, rotCell_face, Function.iterate_succ_apply', ih]

private theorem rotFace_iterate_prev_ne (ax : Axis) (m : TwistPower) :
    (rotFace ax)^[m.toNat] ⟨ax.prev, .pos⟩ ≠ ⟨ax.prev, .pos⟩ := by
  cases ax <;> cases m <;> decide

private theorem mkEdgedFace_prev_toPerm_ne_self (t : BasicTwist p .edged L) :
    let c := Cell.mkEdgedFace ⟨t.axis.prev, .pos⟩ t.slice .posInf
    t.toPerm c ≠ c := by
  intro c heq
  have hcoord : c.coord t.axis = t.slice := mkEdgedFace_prev_coord_self t.axis t.slice .posInf
  rw [t.toPerm_apply_of_eq hcoord] at heq
  have hface := congrArg (fun d : Cell p .edged L ↦ d.face) heq
  rw [rotCell_pow_face_eq] at hface
  exact rotFace_iterate_prev_ne t.axis t.power hface

/-- Every basic sequence on an edged cube that converges over $f_{\mathrm{solved}}$ is
twist-finite. -/
theorem isTwistFinite_of_isConvergentOver_fSolved_edged {s : BasicSeq p .edged L}
    (hs : s.IsConvergentOver fSolved) : s.IsTwistFinite := by
  rw [BasicSeq.isTwistFinite_def]; intro t; by_contra hinf
  obtain ⟨θ, hθ_le, hl, hunb⟩ := exists_limit_unbounded_moves hinf
  let fθ : Config p .edged L := s.trace fSolved θ
  have hfθ_acc : IsAccessible fθ := ⟨s.take θ hθ_le, s.act_take fSolved hθ_le⟩
  have hfθ_leg : fθ.IsLegal := hs.trace_isLegal hθ_le
  have hfix_col : ∀ d : Cell p .edged L, fθ (t.toPerm d) = fθ d :=
    trace_limit_toPerm_eq_of_unbounded hl hfθ_leg hunb
  let c : Cell p .edged L := Cell.mkEdgedFace ⟨t.axis.prev, .pos⟩ t.slice .posInf
  have hc_ne : t.toPerm c ≠ c := mkEdgedFace_prev_toPerm_ne_self t
  have hc_ax : c.coord t.axis.prev = .posInf := mkEdgedFace_prev_coord_prev t.axis t.slice .posInf
  have hc_nx : c.coord t.axis = t.slice := mkEdgedFace_prev_coord_self t.axis t.slice .posInf
  have hc_pr : c.coord t.axis.next = .posInf := mkEdgedFace_prev_coord_next t.axis t.slice .posInf
  by_cases hext : t.slice.IsExtreme
  · obtain ⟨sgn, hsgn⟩ := (ExtCoord.isExtreme_iff t.slice).mp hext
    let c' : Cell p .edged L := Cell.mkEdgedFace ⟨t.axis.next, .pos⟩ .posInf sgn.toExtCoord
    let c'' : Cell p .edged L := Cell.mkEdgedFace ⟨t.axis, sgn⟩ .posInf .posInf
    have hc'_ax : c'.coord t.axis.next = .posInf :=
      mkEdgedFace_next_coord_next t.axis .posInf sgn.toExtCoord
    have hc'_nx : c'.coord t.axis.prev = .posInf :=
      mkEdgedFace_next_coord_prev t.axis .posInf sgn.toExtCoord
    have hc'_pr : c'.coord t.axis = sgn.toExtCoord :=
      mkEdgedFace_next_coord_self t.axis .posInf sgn.toExtCoord
    have hc''_ax : c''.coord t.axis = sgn.toExtCoord := Cell.mkEdgedFace_coord_axis _ _ _
    have hc''_nx : c''.coord t.axis.next = .posInf := Cell.mkEdgedFace_coord_next _ _ _
    have hc''_pr : c''.coord t.axis.prev = .posInf := Cell.mkEdgedFace_coord_prev _ _ _
    have hax_eq : ∀ i : Axis, i = t.axis ∨ i = t.axis.next ∨ i = t.axis.prev := fun i ↦ by
      cases t.axis <;> cases i <;> decide
    have hc_corner : c.IsCorner := fun i ↦ by
      rcases hax_eq i with rfl | rfl | rfl
      · exact hc_nx ▸ hext
      · rw [hc_pr]; exact ExtCoord.isExtreme_posInf
      · rw [hc_ax]; exact ExtCoord.isExtreme_posInf
    have hcc' : c.coord = c'.coord := by
      ext i; rcases hax_eq i with rfl | rfl | rfl
      · rw [hc_nx, hc'_pr, hsgn]
      · rw [hc_pr, hc'_ax]
      · rw [hc_ax, hc'_nx]
    have hcc'' : c'.coord = c''.coord := by
      ext i; rcases hax_eq i with rfl | rfl | rfl
      · rw [hc'_pr, hc''_ax]
      · rw [hc'_ax, hc''_nx]
      · rw [hc'_nx, hc''_pr]
    have hadj : AreMutuallyAdjacentCorners c c' c'' :=
      ⟨hc_corner, fun i ↦ hcc' ▸ hc_corner i, fun i ↦ (hcc'.trans hcc'') ▸ hc_corner i,
        hcc', hcc'',
        fun h ↦ (Axis.next_ne_prev t.axis).symm (congrArg (fun d ↦ d.face.axis) h),
        fun h ↦ Axis.next_ne_self t.axis (congrArg (fun d ↦ d.face.axis) h),
        fun h ↦ Axis.prev_ne_self t.axis (congrArg (fun d ↦ d.face.axis) h)⟩
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hfθ_leg c)
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hfθ_leg c')
    obtain ⟨γ'', hγ''⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hfθ_leg c'')
    exact hc_ne (lemma_color_coupling_corners hfθ_acc hfθ_leg hadj
      ((t.areMutuallyAdjacentCorners_toPerm_iff c c' c'').mpr hadj)
      hγ hγ' hγ'' ((hfix_col c).trans hγ) ((hfix_col c').trans hγ')
      ((hfix_col c'').trans hγ'')).1.symm
  · obtain ⟨a, ha⟩ := (ExtCoord.isInner_iff t.slice).mp
      ((ExtCoord.not_isExtreme_iff_isInner _).mp hext)
    have hc_in : (c.coord t.axis).IsInner := hc_nx.symm ▸ ha ▸ ExtCoord.isInner_inner a
    have hc_edge : c.IsEdge := (Cell.isEdge_iff_existsUnique_inner c).mpr
      ⟨t.axis, hc_in, fun j hj ↦ by
        have hax_eq : j = t.axis ∨ j = t.axis.next ∨ j = t.axis.prev := by
          cases t.axis <;> cases j <;> decide
        rcases hax_eq with rfl | rfl | rfl
        · rfl
        · rw [hc_pr] at hj; exact absurd hj ExtCoord.not_isInner_posInf
        · rw [hc_ax] at hj; exact absurd hj ExtCoord.not_isInner_posInf⟩
    let c' := c.coupledEdgePartner
    have hce : AreCoupledEdgeCells c c' := Cell.areCoupledEdgeCells_coupledEdgePartner hc_edge
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hfθ_leg c)
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hfθ_leg c')
    exact hc_ne (lemma_color_coupling_edges hfθ_acc hfθ_leg hce
      ((t.areCoupledEdgeCells_toPerm_iff c c').mpr hce) (t.toPerm_mem_clusterSet c)
      hγ hγ' ((hfix_col c).trans hγ) ((hfix_col c').trans hγ')).1.symm
/-- On an edged cube, universal convergence is equivalent to twist-finiteness. -/
theorem isUniversallyConvergent_edged_iff_isTwistFinite (s : BasicSeq p .edged L) :
    s.IsUniversallyConvergent ↔ s.IsTwistFinite :=
  ⟨fun hs ↦ isTwistFinite_of_isConvergentOver_fSolved_edged (hs.isConvergentOver isLegal_fSolved),
   BasicSeq.IsTwistFinite.isUniversallyConvergent⟩
/-- On an edged cube, convergence over $f_{\mathrm{solved}}$ is equivalent to twist-finiteness. -/
theorem isConvergentOver_fSolved_edged_iff_isTwistFinite (s : BasicSeq p .edged L) :
    s.IsConvergentOver fSolved ↔ s.IsTwistFinite :=
  ⟨isTwistFinite_of_isConvergentOver_fSolved_edged,
   fun hs ↦ hs.isUniversallyConvergent.isConvergentOver isLegal_fSolved⟩
/-- On an edged cube, convergence over $f_{\mathrm{solved}}$ is equivalent to universal
convergence. -/
theorem isConvergentOver_fSolved_edged_iff_isUniversallyConvergent (s : BasicSeq p .edged L) :
    s.IsConvergentOver fSolved ↔ s.IsUniversallyConvergent :=
  (isConvergentOver_fSolved_edged_iff_isTwistFinite s).trans
    (isUniversallyConvergent_edged_iff_isTwistFinite s).symm
/-- For the edged cube $\bar{\mathcal{Q}}_L$ (and its even-parity counterpart), basic sequences
convergent over $f_{\mathrm{solved}}$, universally convergent basic sequences, and twist-finite
basic sequences coincide. -/
theorem lemma_edged_convergence (s : BasicSeq p .edged L) :
    (s.IsConvergentOver fSolved ↔ s.IsUniversallyConvergent) ∧
      (s.IsUniversallyConvergent ↔ s.IsTwistFinite) ∧
      (s.IsConvergentOver fSolved ↔ s.IsTwistFinite) :=
  ⟨isConvergentOver_fSolved_edged_iff_isUniversallyConvergent s,
   isUniversallyConvergent_edged_iff_isTwistFinite s,
   isConvergentOver_fSolved_edged_iff_isTwistFinite s⟩

/-! ### 4. Group Structure and Solvability of Edged Scrambles -/
/-- Submonoid of $\mathbf{m}_L$ consisting of basic sequences on an edged cube that converge over
$f_{\mathrm{solved}}$. -/
noncomputable def edgedConvSubmonoid (p : Parity) (L : Type u) :
    Submonoid (BasicSeq p .edged L) where
  carrier := {s | s.IsConvergentOver fSolved}
  one_mem' := BasicSeq.isUniversallyConvergent_one.isConvergentOver isLegal_fSolved
  mul_mem' hτ hσ := (isConvergentOver_fSolved_edged_iff_isUniversallyConvergent _).mpr
    (((isConvergentOver_fSolved_edged_iff_isUniversallyConvergent _).mp hτ).mul
      ((isConvergentOver_fSolved_edged_iff_isUniversallyConvergent _).mp hσ))
@[simp] theorem mem_edgedConvSubmonoid_iff {s : BasicSeq p .edged L} :
    s ∈ edgedConvSubmonoid p L ↔ s.IsConvergentOver fSolved := Iff.rfl
/-- On an edged cube, `edgedConvSubmonoid p L` coincides with `ucSubmonoid p .edged L`. -/
theorem edgedConvSubmonoid_eq_ucSubmonoid (p : Parity) (L : Type u) :
    edgedConvSubmonoid p L = ucSubmonoid p .edged L :=
  Submonoid.ext fun s ↦
    (isConvergentOver_fSolved_edged_iff_isUniversallyConvergent s).trans mem_ucSubmonoid_iff.symm
/-- Multiplicative congruence on `edgedConvSubmonoid p L` induced by `SameAction` ($\sim$). -/
noncomputable def edgedConvSameActionCon (p : Parity) (L : Type u) :
    Con (edgedConvSubmonoid p L) := (sameActionCon p .edged L).comap Subtype.val fun _ _ ↦ rfl
@[simp] theorem edgedConvSameActionCon_rel {a b : edgedConvSubmonoid p L} :
    edgedConvSameActionCon p L a b ↔ SameAction a.1 b.1 := Iff.rfl
/-- Quotient of $f_{\mathrm{solved}}$-convergent basic sequences on an edged cube modulo $\sim$. -/
abbrev EdgedConvQuot (p : Parity) (L : Type u) : Type (u + 1) :=
  (edgedConvSameActionCon p L).Quotient
/-- Canonical multiplicative isomorphism `edgedConvSubmonoid p L ≃* ucSubmonoid p .edged L`. -/
noncomputable def edgedConvSubmonoidEquiv (p : Parity) (L : Type u) :
    edgedConvSubmonoid p L ≃* ucSubmonoid p .edged L where
  toFun a := ⟨a.1, mem_ucSubmonoid_iff.mpr
    ((isConvergentOver_fSolved_edged_iff_isUniversallyConvergent a.1).mp a.2)⟩
  invFun b := ⟨b.1, (isConvergentOver_fSolved_edged_iff_isUniversallyConvergent b.1).mpr
    (mem_ucSubmonoid_iff.mp b.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ := fun _ ↦ rfl
/-- Canonical multiplicative isomorphism identifying `EdgedConvQuot p L` with $\mathrm{UC}_L$. -/
noncomputable def thm_edged_group (p : Parity) (L : Type u) :
    EdgedConvQuot p L ≃* UCL p .edged L := by
  let fwd : EdgedConvQuot p L →* UCL p .edged L :=
    (edgedConvSameActionCon p L).lift
      ((ucSameActionCon p .edged L).mk'.comp (edgedConvSubmonoidEquiv p L).toMonoidHom)
      fun _ _ hab ↦ (Con.eq (ucSameActionCon p .edged L)).mpr
        (ucSameActionCon_rel.mpr (by simpa [edgedConvSubmonoidEquiv] using hab))
  let bwd : UCL p .edged L →* EdgedConvQuot p L :=
    (ucSameActionCon p .edged L).lift
      ((edgedConvSameActionCon p L).mk'.comp (edgedConvSubmonoidEquiv p L).symm.toMonoidHom)
      fun _ _ hab ↦ (Con.eq (edgedConvSameActionCon p L)).mpr
        (edgedConvSameActionCon_rel.mpr
          (by simpa [edgedConvSubmonoidEquiv] using ucSameActionCon_rel.mp hab))
  exact { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul,
          left_inv := fun q ↦ by induction q using Con.induction_on; rfl,
          right_inv := fun q ↦ by induction q using Con.induction_on; rfl }
namespace EdgedConvQuot
/-- Quotient projection `edgedConvSubmonoid p L →* EdgedConvQuot p L`. -/
noncomputable def mkHom : edgedConvSubmonoid p L →* EdgedConvQuot p L :=
  (edgedConvSameActionCon p L).mk'
/-- Group structure on `EdgedConvQuot p L`, with inverse given by the
$(\mathrm{s24Exponent} - 1)$-fold iterate. -/
noncomputable instance instGroup : Group (EdgedConvQuot p L) where
  __ := (inferInstance : Monoid (EdgedConvQuot p L))
  inv := Quotient.lift (fun a : edgedConvSubmonoid p L ↦ mkHom (a ^ (s24Exponent - 1)))
    fun _ _ h ↦ by
      rw [map_pow, map_pow]; exact congrArg (· ^ _) ((Con.eq (edgedConvSameActionCon p L)).mpr h)
  inv_mul_cancel q := by
    induction q using Con.induction_on with | H a =>
    change mkHom (a ^ (s24Exponent - 1)) * mkHom a = 1; rw [← map_mul, ← map_one mkHom]
    have huc := (isConvergentOver_fSolved_edged_iff_isUniversallyConvergent a.1).mp a.2
    exact (Con.eq _).mpr
      (edgedConvSameActionCon_rel.mpr (BasicSeq.sameAction_pow_pred_s24Exponent_mul huc))
@[simp] theorem pow_s24Exponent_eq_one (g : EdgedConvQuot p L) : g ^ s24Exponent = 1 := by
  apply (thm_edged_group p L).injective; rw [map_pow, map_one, UCL.pow_s24Exponent_eq_one]
/-- Every element of `EdgedConvQuot p L` has finite order at most `s24Exponent`. -/
theorem orderOf_le_s24Exponent (g : EdgedConvQuot p L) : orderOf g ≤ s24Exponent :=
  Nat.le_of_dvd s24Exponent_pos (orderOf_dvd_iff_pow_eq_one.mpr (pow_s24Exponent_eq_one g))
end EdgedConvQuot
/-- Finite powers of a twist-finite basic sequence are twist-finite. -/
theorem BasicSeq.IsTwistFinite.pow {s : BasicSeq p k L} (hs : s.IsTwistFinite) (n : ℕ) :
    (s ^ n).IsTwistFinite := by
  induction n with
  | zero => simp [BasicSeq.one_def]
  | succ _ ih => rw [pow_succ', BasicSeq.mul_def]; exact ih.concat hs
/-- Every $f_{\mathrm{solved}}$-convergent $\theta$-scramble `s` of the edged cube is solved by the
twist-finite sequence `s ^ (s24Exponent - 1)` of length $\theta \cdot (k - 1)$, where
$k = \mathrm{s24Exponent} = \mathrm{lcm}\{\lvert\pi\rvert : \pi \in S_{24}\}$. -/
theorem edged_scramble_solvable {s : BasicSeq p .edged L} (hs : s.IsConvergentOver fSolved) :
    (s ^ (s24Exponent - 1)).IsTwistFinite ∧
      (s ^ (s24Exponent - 1)).IsConvergentOver (s.act fSolved) ∧
      (s ^ (s24Exponent - 1)).len = s.len * ((s24Exponent - 1 : ℕ) : Ordinal.{u}) ∧
      (s ^ (s24Exponent - 1)).act (s.act fSolved) = fSolved ∧
      IsSolvableIn (s.act fSolved) (s.len * ((s24Exponent - 1 : ℕ) : Ordinal.{u})) := by
  have hs_tf : s.IsTwistFinite := isTwistFinite_of_isConvergentOver_fSolved_edged hs
  have hs_uc : s.IsUniversallyConvergent := hs_tf.isUniversallyConvergent
  have hact : (s ^ (s24Exponent - 1)).act (s.act fSolved) = fSolved := by
    rw [← BasicSeq.act_mul,
      (sameAction_def _ _).mp (BasicSeq.sameAction_pow_pred_s24Exponent_mul hs_uc) fSolved,
      BasicSeq.act_one]
  have hconv : (s ^ (s24Exponent - 1)).IsConvergentOver (s.act fSolved) := by
    rw [BasicSeq.isConvergentOver_def, hact]; exact isLegal_fSolved
  have hlen := BasicSeq.pow_len s (s24Exponent - 1)
  exact ⟨hs_tf.pow (s24Exponent - 1), hconv, hlen, hact, ⟨s ^ (s24Exponent - 1), hlen, hact⟩⟩
/-- If `s` scrambles $f_{\mathrm{solved}}$ to a legal edged configuration `f`, then `f` is solvable
in `s.len * (s24Exponent - 1)` moves and `shortestSolveLen f` satisfies the same upper bound. -/
theorem shortestSolveLen_edged_le_of_act_eq {f : Config p .edged L} (hf_leg : f.IsLegal)
    {s : BasicSeq p .edged L} (hs_act : s.act fSolved = f) :
    IsSolvableIn f (s.len * ((s24Exponent - 1 : ℕ) : Ordinal.{u})) ∧
      shortestSolveLen f ≤ s.len * ((s24Exponent - 1 : ℕ) : Ordinal.{u}) := by
  subst hs_act
  have hsolv := (edged_scramble_solvable ((s.isConvergentOver_def fSolved).mpr hf_leg)).2.2.2.2
  exact ⟨hsolv, shortestSolveLen_le hsolv⟩
/-- Every legal accessible configuration `f` of the edged cube is solvable in principle. -/
theorem isSolvable_of_isAccessible_edged {f : Config p .edged L}
    (hf_acc : IsAccessible f) (hf_leg : f.IsLegal) : IsSolvable f := by
  obtain ⟨s, rfl⟩ := hf_acc
  exact ⟨s ^ (s24Exponent - 1),
    (edged_scramble_solvable ((s.isConvergentOver_def fSolved).mpr hf_leg)).2.2.2.1⟩

/-! ### 5. Twist-Finite Length Bounds and God's Number for the Edged Cube -/
private def extCoordEncode : ExtCoord p L → Option (Option (Option (L ⊕ L)))
  | .negInf => none | .posInf => some none | .inner (.zero _) => some (some none)
  | .inner (.neg r) => some (some (some (.inl r))) | .inner (.pos r) => some (some (some (.inr r)))
private theorem extCoordEncode_injective :
    Function.Injective (extCoordEncode (p := p) (L := L)) := fun x y h ↦ by
  rcases x with _ | ⟨r | _ | r⟩ | _ <;> rcases y with _ | ⟨s | _ | s⟩ | _ <;>
    simp_all [extCoordEncode]
/-- For infinite `L`, the set of basic twists `BasicTwist p k L` has cardinality `#L`. -/
@[simp] theorem card_basicTwist (p : Parity) (k : CubeKind) (L : Type u) [Infinite L] :
    #(BasicTwist p k L) = #L := by
  apply le_antisymm
  · let enc : BasicTwist p k L → ULift.{u} Axis × Option (Option (Option (L ⊕ L))) ×
        ULift.{u} TwistPower := fun t ↦ (ULift.up t.axis, extCoordEncode t.slice, ULift.up t.power)
    have henc : Function.Injective enc := fun t₁ t₂ h ↦ BasicTwist.ext
      (ULift.up_injective (congrArg Prod.fst h))
      (extCoordEncode_injective (congrArg (Prod.fst ∘ Prod.snd) h))
      (ULift.up_injective (congrArg (Prod.snd ∘ Prod.snd) h))
    have hinf : ℵ₀ ≤ #L := Cardinal.aleph0_le_mk L
    have h3 : (3 : Cardinal.{u}) ≤ #L := (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans hinf
    refine (Cardinal.mk_le_of_injective henc).trans_eq ?_
    simp [Cardinal.mk_fintype, Axis.card, TwistPower.card,
      Cardinal.mul_eq_left hinf h3 (by norm_num), Cardinal.mul_eq_right hinf h3 (by norm_num)]
  · refine Cardinal.mk_le_of_injective (f := fun r : L ↦ (⟨.x, .inner (.pos r), .one⟩ :
      BasicTwist p k L)) fun _ _ h ↦ by simpa using congrArg BasicTwist.slice h
/-- For infinite `L`, every twist-finite basic sequence `s : BasicSeq p k L` has ordinal length
strictly less than `(Order.succ (#L)).ord`. -/
theorem BasicSeq.IsTwistFinite.len_lt_succ_ord [Infinite L] {s : BasicSeq p k L}
    (hs : s.IsTwistFinite) : s.len < (Order.succ (#L)).ord := by
  classical
  let ft (t : BasicTwist p k L) : Fintype {i : Set.Iio s.len // s.moves i = t} :=
    @Fintype.ofFinite _ ((s.isTwistFinite_def.mp hs) t)
  let eqv (t : BasicTwist p k L) :
      {i : Set.Iio s.len // s.moves i = t} ≃ Fin (@Fintype.card _ (ft t)) :=
    @Fintype.equivFin _ (ft t)
  let idx (t : BasicTwist p k L) (i : Set.Iio s.len) (hi : s.moves i = t) : ℕ :=
    (eqv t ⟨i, hi⟩).val
  let φ : Set.Iio s.len → ULift.{u + 1} (BasicTwist p k L × ULift.{u} ℕ) :=
    fun i ↦ ULift.up (s.moves i, ULift.up (idx (s.moves i) i rfl))
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
    have hp := ULift.up_injective h
    have ht : s.moves i₁ = s.moves i₂ := congrArg Prod.fst hp
    have hn : idx (s.moves i₁) i₁ rfl = idx (s.moves i₂) i₂ rfl :=
      ULift.up_injective (congrArg Prod.snd hp)
    have hcast : ∀ (t : BasicTwist p k L) (ht' : s.moves i₁ = t),
        idx t i₁ ht' = idx (s.moves i₁) i₁ rfl := by rintro _ rfl; rfl
    exact congrArg Subtype.val ((eqv (s.moves i₂)).injective
      (Fin.ext ((hcast (s.moves i₂) ht).trans hn)))
  have hle_lift : #(Set.Iio s.len) ≤ #(ULift.{u + 1} (BasicTwist p k L × ULift.{u} ℕ)) :=
    Cardinal.mk_le_of_injective hφ_inj
  rw [Ordinal.cardinalMk_Iio, Cardinal.mk_uLift, Cardinal.lift_le] at hle_lift
  have hprod : #(BasicTwist p k L × ULift.{u} ℕ) = #L := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, card_basicTwist, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.mul_eq_left (Cardinal.aleph0_le_mk L)
        (Cardinal.aleph0_le_mk L) Cardinal.aleph0_ne_zero]
  exact Cardinal.lt_ord.mpr ((hle_lift.trans_eq hprod).trans_lt (Order.lt_succ (#L)))
/-- For infinite `L`, multiplying any ordinal `θ < (Order.succ (#L)).ord` by `n : ℕ` preserves the
strict upper bound `< (Order.succ (#L)).ord`. -/
theorem ord_mul_natCast_lt_succ_ord [Infinite L] {θ : Ordinal.{u}}
    (hθ : θ < (Order.succ (#L)).ord) (n : ℕ) : θ * (n : Ordinal.{u}) < (Order.succ (#L)).ord := by
  rw [Cardinal.lt_ord] at hθ ⊢
  have hcard : θ.card ≤ #L := Order.lt_succ_iff.mp hθ
  have hn : ((n : Ordinal.{u})).card ≤ #L := by
    simpa using Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk L)
  rw [Ordinal.card_mul]
  exact ((mul_le_mul' hcard hn).trans_eq
    (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk L))).trans_lt (Order.lt_succ (#L))
/-- For every ordinal `θ < (Order.succ (#L)).ord`, there exists a twist-finite basic sequence
`s : BasicSeq p k L` of exact length `s.len = θ`. -/
theorem exists_isTwistFinite_of_lt_succ_ord (p : Parity) (k : CubeKind)
    {θ : Ordinal.{u}} (hθ : θ < (Order.succ (#L)).ord) :
    ∃ s : BasicSeq p k L, s.IsTwistFinite ∧ s.len = θ := by
  have hcard : θ.card ≤ #L := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hθ)
  have hlift : Cardinal.lift.{u} #(Set.Iio θ) ≤ Cardinal.lift.{u + 1} (#L) := by
    rwa [Ordinal.cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_le]
  obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp hlift
  let s : BasicSeq p k L := ⟨θ, fun i ↦ ⟨.x, .inner (.pos (emb i)), .one⟩⟩
  refine ⟨s, (s.isTwistFinite_def).mpr fun t ↦ Set.Subsingleton.finite fun i₁ hi₁ i₂ hi₂ ↦ ?_, rfl⟩
  have hpos : (Layer.pos (emb i₁) : Layer p L) = .pos (emb i₂) := by
    simpa [s] using congrArg BasicTwist.slice (hi₁.trans hi₂.symm)
  exact emb.injective (Layer.pos_injective hpos)
/-- For infinite `L`, every legal accessible configuration `f` of the edged cube has shortest
solve length strictly less than `(Order.succ (#L)).ord`. -/
theorem shortestSolveLen_lt_succ_ord_edged [Infinite L] {f : Config p .edged L}
    (hf_acc : IsAccessible f) (hf_leg : f.IsLegal) :
    shortestSolveLen f < (Order.succ (#L)).ord := by
  obtain ⟨s, rfl⟩ := hf_acc
  have htf : s.IsTwistFinite :=
    isTwistFinite_of_isConvergentOver_fSolved_edged ((s.isConvergentOver_def fSolved).mpr hf_leg)
  exact (shortestSolveLen_edged_le_of_act_eq hf_leg rfl).2.trans_lt
    (ord_mul_natCast_lt_succ_ord htf.len_lt_succ_ord (s24Exponent - 1))
/-- For infinite `L`, shortest solve lengths of legal accessible configurations on
`Cell p .edged L` are bounded above and God's number is at most `(Order.succ (#L)).ord`. -/
theorem godsNumber_edged_le_succ_ord (p : Parity) (L : Type u) [Infinite L] :
    BddAbove (shortestSolveLen '' {f : Config p .edged L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber p .edged L ≤ (Order.succ (#L)).ord :=
  godsNumber_le_of_forall_le fun _ ha hl ↦ (shortestSolveLen_lt_succ_ord_edged ha hl).le
/-- If `#L = Cardinal.aleph α`, then shortest solve lengths of legal accessible configurations on
`Cell p .edged L` are bounded above and God's number is at most
`(Cardinal.aleph (Order.succ α)).ord`. -/
theorem cor_edged_godsNumber {p : Parity} {L : Type u} {α : Ordinal.{u}}
    (hL : #L = Cardinal.aleph α) :
    BddAbove (shortestSolveLen '' {f : Config p .edged L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber p .edged L ≤ (Cardinal.aleph (Order.succ α)).ord := by
  have : Infinite L := Cardinal.aleph0_le_mk_iff.mp (hL ▸ Cardinal.aleph0_le_aleph α)
  obtain ⟨hbdd, hle⟩ := godsNumber_edged_le_succ_ord p L
  exact ⟨hbdd, by rwa [hL, Cardinal.succ_aleph, ← Order.succ_eq_add_one] at hle⟩
/-- Specialization of `cor_edged_godsNumber` to $\bar{\mathcal{Q}}_L$ (`EdgedCube L`): if
`#L = Cardinal.aleph α`, then God's number is at most `(Cardinal.aleph (Order.succ α)).ord`. -/
theorem cor_edgedCube_godsNumber {L : Type u} {α : Ordinal.{u}}
    (hL : #L = Cardinal.aleph α) :
    BddAbove (shortestSolveLen '' {f : Config .odd .edged L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber .odd .edged L ≤ (Cardinal.aleph (Order.succ α)).ord :=
  cor_edged_godsNumber hL

end Papers.arxiv_2502_01650
