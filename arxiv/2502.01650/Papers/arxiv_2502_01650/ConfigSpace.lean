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

public import Papers.arxiv_2502_01650.EdgelessAlgorithm
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Infinitary Rubik's Cubes: Edgeless Configuration Space and Diagonal Realization

Section 5.3 of Tisdell (`arXiv:2502.01650v1`) under standard Lean axioms: configuration-space
subsets $\mathfrak{S}^{\mathrm{face}}$, $\mathfrak{L}[f_{\mathrm{solved}}]$, $\mathfrak{S}$,
two-way isolation (`not_isAccessibleFrom_std_of_not_isStandard`), **Theorem 19**
(`thm_inclusions`, `thm_inclusions_aleph0`), the even-cube standardness criterion
(`isStandard_even_iff`), finite non-face-invariant accessibility
(`isAccessible_of_finite_nonFaceInvariant`), and arbitrary diagonal cluster realization
(`exists_accessible_diagonal_patterns`).

## Source correspondence
* `thm:inclusions` (`arXiv:2502.01650v1`, Section 5.3, lines 745–763): Theorem 19.
* Section 5.3 Remark & Diagonal Realization (`arXiv:2502.01650v1`, lines 765–786).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_01650

open Cardinal

universe u

/-! ### 1. Configuration-Space Subsets -/

/-- The set $\mathfrak{S}$ of standard configurations of `Cell p .edgeless L`. -/
def stdConfigs (p : Parity) (L : Type u) : Set (Config p .edgeless L) := {f | f.IsStandard}

/-- The set $\mathfrak{S}^{\mathrm{face}}$ of face-twist-invariant standard configurations. -/
def faceInvariantStdConfigs (p : Parity) (L : Type u) : Set (Config p .edgeless L) :=
  {f | f.IsStandard ∧ f.IsFaceTwistInvariant}

/-- The set $\mathfrak{L}[f_{\mathrm{solved}}]$ of legal accessible configurations. -/
def legalAccessibleConfigs (p : Parity) (L : Type u) : Set (Config p .edgeless L) :=
  {f | IsAccessible f ∧ f.IsLegal}

@[simp] theorem mem_stdConfigs_iff {p : Parity} {L : Type u} {f : Config p .edgeless L} :
    f ∈ stdConfigs p L ↔ f.IsStandard := Iff.rfl

@[simp] theorem mem_faceInvariantStdConfigs_iff {p : Parity} {L : Type u}
    {f : Config p .edgeless L} :
    f ∈ faceInvariantStdConfigs p L ↔ f.IsStandard ∧ f.IsFaceTwistInvariant := Iff.rfl

@[simp] theorem mem_legalAccessibleConfigs_iff {p : Parity} {L : Type u}
    {f : Config p .edgeless L} :
    f ∈ legalAccessibleConfigs p L ↔ IsAccessible f ∧ f.IsLegal := Iff.rfl

/-- `fSolved` belongs to $\mathfrak{S}^{\mathrm{face}}$. -/
theorem fSolved_mem_faceInvariantStdConfigs {p : Parity} {L : Type u} :
    (fSolved : Config p .edgeless L) ∈ faceInvariantStdConfigs p L :=
  ⟨isStandard_fSolved, isFaceTwistInvariant_fSolved⟩

/-! ### 2. Two-Way Isolation of Standard Configurations -/

private theorem perm_inv_eq {α : Type*} {σ : Equiv.Perm α} {x y : α} (h : σ y = x) :
    σ⁻¹ x = y := by rw [← h]; exact σ.symm_apply_apply y

private theorem card_trace_color_le {p : Parity} {L : Type u} (s : BasicSeq p .edgeless L)
    (f : Config p .edgeless L) {c : Cell p .edgeless L} (hc : ¬ c.IsCenter)
    (col : CubeColor) (η : Ordinal.{u}) :
    (Finset.univ.filter fun g : OctaRot ↦ s.trace f η (g • c) = some col).card ≤
      (Finset.univ.filter fun g : OctaRot ↦ f (g • c) = some col).card := by
  refine Ordinal.limitRecOn η (by rw [s.trace_zero]) (fun ξ ih ↦ ?_) (fun l hl ih ↦ ?_)
  · by_cases hξ : ξ < s.len
    · rw [s.trace_add_one_of_lt f hξ]
      let t := s.moves ⟨ξ, hξ⟩
      let φ : OctaRot → OctaRot := fun g ↦ (octaRotEquivClusterSet hc).symm
        ⟨t.toPerm⁻¹ (g • c), (clusterSet_smul g c) ▸ t.toPerm_inv ▸ t.inv.toPerm_mem_clusterSet _⟩
      have hφ : ∀ g : OctaRot, φ g • c = t.toPerm⁻¹ (g • c) := fun g ↦
        congrArg Subtype.val ((octaRotEquivClusterSet hc).apply_symm_apply _)
      refine le_trans (Finset.card_le_card_of_injOn φ (fun g hg ↦ ?_) fun g₁ _ g₂ _ h ↦ ?_) ih
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          permAct_apply] at hg ⊢
        rwa [hφ]
      · exact OctaRot.smul_left_cancel_of_not_isCenter hc
          (t.toPerm⁻¹.injective (by simpa [hφ] using congrArg (fun x : OctaRot ↦ x • c) h))
    · rw [s.trace_add_one_of_ge f (le_of_not_gt hξ)]; exact ih
  · classical
    let F := Finset.univ.filter fun g : OctaRot ↦ s.trace f l (g • c) = some col
    have hex : ∀ g ∈ F, ∃ α < l, ∀ ξ < l, α ≤ ξ → s.trace f ξ (g • c) = some col := fun g hg ↦ by
      have hg' := (Finset.mem_filter.mp hg).2
      rwa [s.trace_limit f hl (g • c), limitCellVal_eq_some_iff] at hg'
    let αOf : OctaRot → Ordinal.{u} := fun g ↦ if hg : g ∈ F then (hex g hg).choose else 0
    have hsup : F.sup αOf < l :=
      (Finset.sup_lt_iff hl.pos).mpr fun g hg ↦ by simp [αOf, hg, (hex g hg).choose_spec.1]
    have hsub : F ⊆ Finset.univ.filter fun g : OctaRot ↦ s.trace f (F.sup αOf) (g • c) =
        some col := fun g hg ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, (hex g hg).choose_spec.2 _ hsup
        (by simpa [αOf, hg] using Finset.le_sup (f := αOf) hg)⟩
    exact (Finset.card_le_card hsub).trans (ih (F.sup αOf) hsup)

private theorem rotCell_center_eq_self {L : Type u} {d : Cell .odd .edgeless L}
    (hd : d.IsCenter) {ax : Axis} (hax : d.face.axis = ax) : rotCell ax d = d := by
  apply Cell.ext_coord_edgeless; ext i; rw [rotCell_coord]
  have hz : ∀ j : Axis, j ≠ ax → d.coord j = 0 :=
    fun j hj ↦ (ExtCoord.isZero_odd_iff _).mp (hd j (hax.symm ▸ hj))
  cases ax <;> cases i <;> simp [hz]

private theorem twist_center_action' {p : Parity} {L : Type u} (t : BasicTwist p .edgeless L) :
    ∃ r : OctaRot, ∀ d : Cell p .edgeless L, d.IsCenter → t.toPerm⁻¹ d = r • d := by
  cases p with
  | even => exact ⟨1, fun d hd ↦ absurd hd (Cell.not_isCenter_even d)⟩
  | odd =>
    rw [← BasicTwist.toPerm_inv]
    by_cases hzero : t.slice.IsZero
    · refine ⟨(axisOctaRot t.axis) ^ t.power.inv.toNat, fun d hd ↦ ?_⟩
      have hqt : ∀ c : Cell .odd .edgeless L, c.IsCenter →
          quarterTurn t.axis t.slice c = axisOctaRot t.axis • c := fun c hc ↦ by
        by_cases hax : t.axis = c.face.axis
        · have hne : c.coord t.axis ≠ t.slice := fun h ↦ by
            have hext : t.slice.IsExtreme := h ▸ hax ▸ c.coord_face_isExtreme
            obtain ⟨_, hz⟩ := (ExtCoord.isZero_iff_exists t.slice).mp hzero; simp [hz] at hext
          rw [quarterTurn_apply_of_ne t.axis t.slice hne, axisOctaRot_smul_cell,
            rotCell_center_eq_self hc hax.symm]
        · rw [quarterTurn_apply_of_eq t.axis t.slice (ExtCoord.eq_of_isZero (hc t.axis hax) hzero),
            axisOctaRot_smul_cell]
      have hpow : ∀ (n : ℕ) (c : Cell .odd .edgeless L), c.IsCenter →
          ((quarterTurn t.axis t.slice) ^ n) c = ((axisOctaRot t.axis) ^ n) • c :=
        fun n ↦ Nat.rec (fun _ _ ↦ by simp) (fun _ ih c hc ↦ by
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, mul_smul, ih c hc]
          exact hqt _ ((OctaRot.isCenter_smul_iff _ _).mpr hc)) n
      rw [BasicTwist.toPerm_def, t.inv_axis, t.inv_slice, t.inv_power]
      exact hpow t.power.inv.toNat d hd
    · refine ⟨1, fun d hd ↦ ?_⟩
      have hqt : quarterTurn t.axis t.slice d = d := by
        by_cases hcoord : d.coord t.axis = t.slice
        · have hax : d.face.axis = t.axis := ((d.coord_edgeless_isExtreme_iff t.axis).mp (by
            by_contra hnot; exact hzero (hcoord ▸ hd t.axis fun e ↦
              hnot (by rw [e, d.coord_face]; exact ExtCoord.isExtreme_toExtCoord _)))).symm
          rw [quarterTurn_apply_of_eq t.axis t.slice hcoord, rotCell_center_eq_self hd hax]
        · exact quarterTurn_apply_of_ne t.axis t.slice hcoord
      have hpow : ∀ n : ℕ, ((quarterTurn t.axis t.slice) ^ n) d = d := fun n ↦
        Nat.rec rfl (fun _ ih ↦ by rw [pow_succ', Equiv.Perm.mul_apply, ih, hqt]) n
      rw [BasicTwist.toPerm_def, t.inv_axis, t.inv_slice, t.inv_power, hpow, one_smul]

private theorem trace_center_orbit_of_isConvergentOver {p : Parity} {L : Type u}
    {s : BasicSeq p .edgeless L} {f : Config p .edgeless L} (hs : s.IsConvergentOver f)
    {η : Ordinal.{u}} (hη : η ≤ s.len) :
    ∃ g : OctaRot, ∀ d : Cell p .edgeless L, d.IsCenter → s.trace f η d = f (g • d) := by
  refine Ordinal.limitRecOn η ?_ (fun ξ ih hξ1 ↦ ?_) (fun l hl ih hl_le ↦ ?_) hη
  · intro _; exact ⟨1, fun d _ ↦ by rw [s.trace_zero, one_smul]⟩
  · have hξ : ξ < s.len := (Order.lt_succ ξ).trans_le (Order.succ_eq_add_one ξ ▸ hξ1)
    obtain ⟨g, hg⟩ := ih hξ.le; obtain ⟨r, hr⟩ := twist_center_action' (s.moves ⟨ξ, hξ⟩)
    refine ⟨g * r, fun d hd ↦ ?_⟩
    rw [s.trace_add_one_of_lt f hξ, permAct_apply, hr d hd, mul_smul]
    exact hg (r • d) ((OctaRot.isCenter_smul_iff r d).mpr hd)
  · cases p with
    | even => exact ⟨1, fun d hd ↦ absurd hd (Cell.not_isCenter_even d)⟩
    | odd =>
      have hleg_l := (Labelling.isLegal_def _).mp (hs.trace_isLegal hl_le)
      have hstab : ∀ fc : Face, ∃ α < l, ∀ ξ < l, α ≤ ξ →
          s.trace f ξ (Cell.centerOfFace fc) = s.trace f l (Cell.centerOfFace fc) := fun fc ↦ by
        obtain ⟨col, hcol⟩ := Option.ne_none_iff_exists'.mp (hleg_l (Cell.centerOfFace fc))
        obtain ⟨α, hα, hst⟩ := (limitCellVal_eq_some_iff _ _ _).mp
          ((s.trace_limit f hl _).symm.trans hcol)
        exact ⟨α, hα, fun ξ hξ hle ↦ (hst ξ hξ hle).trans hcol.symm⟩
      let αOf : Face → Ordinal.{u} := fun fc ↦ (hstab fc).choose
      have hsup : (Finset.univ : Finset Face).sup αOf < l :=
        (Finset.sup_lt_iff hl.pos).mpr fun fc _ ↦ (hstab fc).choose_spec.1
      obtain ⟨g, hg⟩ := ih _ hsup (hsup.le.trans hl_le)
      refine ⟨g, fun d hd ↦ ?_⟩
      have hd_eq : d = Cell.centerOfFace d.face := Cell.eq_centerOfFace_of_isCenter hd
      have h1 := (hstab d.face).choose_spec.2 _ hsup
        (Finset.le_sup (f := αOf) (Finset.mem_univ d.face))
      rw [hd_eq, ← h1, hg _ (Cell.isCenter_centerOfFace d.face), ← hd_eq]

/-- **Two-way non-accessibility from outside $\mathfrak{S}$** (`thm:inclusions` item 3,
`arXiv:2502.01650v1`, lines 754, 760–761): no standard configuration `f₀` is accessible from any
legal non-standard configuration `f`. -/
theorem not_isAccessibleFrom_std_of_not_isStandard {p : Parity} {L : Type u}
    {f f₀ : Config p .edgeless L} (hf_leg : f.IsLegal) (hf_nstd : ¬ f.IsStandard)
    (hf₀_std : f₀.IsStandard) : ¬ IsAccessibleFrom f f₀ := by
  intro hacc
  obtain ⟨s, hs_act⟩ := (isAccessibleFrom_def f f₀).mp hacc
  have hf₀_leg : f₀.IsLegal := ((Labelling.isStandard_def f₀).mp hf₀_std).1
  have hs_conv : s.IsConvergentOver f := (s.isConvergentOver_def f).mpr (hs_act ▸ hf₀_leg)
  by_cases hc4 : ∀ c : Cell p .edgeless L, ¬ c.IsCenter → (clusterPatternOf f c).HasFourPerColor
  · have hcent : ¬ (∀ c : Cell p .edgeless L, c.IsCenter → ∃ g : OctaRot,
        ∀ d : Cell p .edgeless L, d.IsCenter → f d = fSolved (g • d)) :=
      fun h ↦ hf_nstd ((Labelling.isStandard_def f).mpr ⟨hf_leg, hc4, h⟩)
    push Not at hcent; obtain ⟨c, hc, hno_rot⟩ := hcent
    obtain ⟨g, hg⟩ := trace_center_orbit_of_isConvergentOver hs_conv le_rfl
    obtain ⟨h, hh⟩ := ((Labelling.isStandard_def f₀).mp hf₀_std).2.2 c hc
    obtain ⟨d, hd, hne⟩ := hno_rot (h * g⁻¹); apply hne
    have hgd := hg (g⁻¹ • d) ((OctaRot.isCenter_smul_iff g⁻¹ d).mpr hd)
    rw [← s.act_def, hs_act, smul_inv_smul] at hgd
    rw [← hgd, hh (g⁻¹ • d) ((OctaRot.isCenter_smul_iff g⁻¹ d).mpr hd), mul_smul]
  · push Not at hc4; obtain ⟨c, hc, hnot4⟩ := hc4
    let F : CubeColor → Finset OctaRot := fun γ ↦
      Finset.univ.filter fun g : OctaRot ↦ f (g • c) = some γ
    have hbi : Finset.biUnion Finset.univ F = Finset.univ := by
      ext g; simp [F, Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def f).mp hf_leg (g • c))]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset CubeColor)) F := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne <| Option.some.inj <|
        ((Finset.mem_filter.mp hg₁).2).symm.trans (Finset.mem_filter.mp hg₂).2
    have hsum : ∑ γ : CubeColor, (F γ).card = 24 := by
      rw [← OctaRot.card, ← Finset.card_univ, ← hbi, Finset.card_biUnion hdisj]
    have hlt4 : ∃ col : CubeColor, (F col).card < 4 := by
      obtain ⟨γ₀, hγ₀⟩ := not_forall.mp ((ClusterPattern.hasFourPerColor_def _).not.mp hnot4)
      have hFγ₀ : (F γ₀).card ≠ 4 := by
        simpa [F, eq_some_clusterPatternOf_of_isLegal hf_leg c] using hγ₀
      by_contra hall; push Not at hall
      have hlt := Finset.sum_lt_sum (fun γ _ ↦ hall γ)
        ⟨γ₀, Finset.mem_univ γ₀, lt_of_le_of_ne (hall γ₀) hFγ₀.symm⟩
      simp at hlt; omega
    obtain ⟨col, hcol⟩ := hlt4
    dsimp only [F] at hcol
    have hle := card_trace_color_le s f hc col s.len
    rw [← s.act_def, hs_act] at hle
    have h4₀ := (ClusterPattern.hasFourPerColor_def _).mp
      (((Labelling.isStandard_def f₀).mp hf₀_std).2.1 c hc) col
    have hFeq : (Finset.univ.filter fun g : OctaRot ↦ f₀ (g • c) = some col) =
        Finset.univ.filter fun g : OctaRot ↦ clusterPatternOf f₀ c g = col :=
      Finset.ext fun g ↦ by simp [eq_some_clusterPatternOf_of_isLegal hf₀_leg c g]
    rw [hFeq, h4₀] at hle; omega

/-! ### 3. Theorem 19 (`thm:inclusions`) -/

/-- **Theorem 19** (`thm:inclusions`, `arXiv:2502.01650v1`, Section 5.3, lines 745–763):
structure of the configuration space of the countable edgeless cube `Cell p .edgeless L`. -/
theorem thm_inclusions (p : Parity) (L : Type u) [Countable L] [Nonempty L] :
    (faceInvariantStdConfigs p L ⊂ legalAccessibleConfigs p L ∧
      legalAccessibleConfigs p L ⊆ stdConfigs p L) ∧
    ((∀ f₀ ∈ stdConfigs p L, ∀ f ∈ faceInvariantStdConfigs p L,
      IsAccessibleIn f₀ f (Ordinal.omega0 ^ 2)) ∧
      (fSolved : Config p .edgeless L) ∈ faceInvariantStdConfigs p L) ∧
    (∀ f : Config p .edgeless L, f.IsLegal → f ∉ stdConfigs p L →
      ∀ f₀ ∈ stdConfigs p L, ¬ IsAccessibleFrom f₀ f ∧ ¬ IsAccessibleFrom f f₀) := by
  have hsub1 : faceInvariantStdConfigs p L ⊆ legalAccessibleConfigs p L := fun f ⟨h1, h2⟩ ↦
    let ⟨s, _, hs⟩ := (isAccessibleIn_def fSolved f (Ordinal.omega0 ^ 2)).mp
      (lemma_std_access isStandard_fSolved h1 h2)
    ⟨(isAccessible_def _).mpr ((isAccessibleFrom_def _ _).mpr ⟨s, hs⟩),
      ((Labelling.isStandard_def f).mp h1).1⟩
  have hstrict : ¬ legalAccessibleConfigs p L ⊆ faceInvariantStdConfigs p L := by
    intro hsub; obtain ⟨r₀⟩ := ‹Nonempty L›
    let t : BasicTwist p .edgeless L := ⟨.x, .inner (.pos r₀), .one⟩
    let d : Cell p .edgeless L := Cell.mkFront (.neg r₀) (.pos r₀)
    let d' : Cell p .edgeless L := Cell.mkFront (.pos r₀) (.pos r₀)
    let u : Cell p .edgeless L := Cell.ofFacePlane Face.up (.neg r₀) (.pos r₀)
    have hf₁_leg : ((BasicSeq.singleton t).act fSolved).IsLegal := by
      rw [BasicSeq.act_singleton, isLegal_permAct_iff]; exact isLegal_fSolved
    have hfti := (hsub ⟨(isAccessible_def _).mpr
      ((isAccessibleFrom_def _ _).mpr ⟨BasicSeq.singleton t, rfl⟩), hf₁_leg⟩).2
    have heq := congrFun ((Labelling.isFaceTwistInvariant_def _).mp hfti .z .pos) d
    have htp : t.toPerm = quarterTurn .x (.inner (.pos r₀)) := by simp [t, BasicTwist.toPerm_def]
    have hzd' : quarterTurn .z .posInf d' = d := by
      rw [quarterTurn_apply_of_eq .z .posInf rfl]
      apply Cell.ext_coord_edgeless; ext i; cases i <;> simp [d, d']
    have htu : t.toPerm u = d' := by
      have hux : u.coord .x = .inner (.pos r₀) := Cell.ofFacePlane_coord_prev Face.up _ _
      have huy : u.coord .y = .posInf := Cell.ofFacePlane_coord_axis Face.up _ _
      have huz : u.coord .z = .inner (.neg r₀) := Cell.ofFacePlane_coord_next Face.up _ _
      rw [htp, quarterTurn_apply_of_eq .x (.inner (.pos r₀)) hux]
      apply Cell.ext_coord_edgeless; ext i; cases i <;> simp [d', hux, huy, huz]
    have htd : t.toPerm d = d := by
      rw [htp]; exact quarterTurn_apply_of_ne .x (.inner (.pos r₀)) (by simp [d])
    simp only [Sign.toExtCoord_pos_val, BasicSeq.act_singleton, permAct_apply, perm_inv_eq hzd',
      perm_inv_eq htu, perm_inv_eq htd, fSolved_apply] at heq
    cases heq
  refine ⟨⟨⟨hsub1, hstrict⟩, fun _ ⟨ha, hl⟩ ↦ IsAccessible.isStandard ha hl⟩,
    ⟨fun f₀ hf₀ f hf ↦ lemma_std_access hf₀ hf.1 hf.2, fSolved_mem_faceInvariantStdConfigs⟩,
    fun f hf_leg hf_nstd f₀ hf₀ ↦ ⟨fun hacc ↦ ?_,
      not_isAccessibleFrom_std_of_not_isStandard hf_leg hf_nstd hf₀⟩⟩
  obtain ⟨s, hs_act⟩ := (isAccessibleFrom_def f₀ f).mp hacc
  exact hf_nstd (mem_stdConfigs_iff.mpr <| hs_act ▸
    Labelling.IsStandard.preserved_of_isConvergentOver hf₀ ((s.isConvergentOver_def f₀).mpr
      (hs_act ▸ hf_leg)))

/-- Specialization of **Theorem 19** (`thm:inclusions`) to `#L = Cardinal.aleph0`. -/
theorem thm_inclusions_aleph0 (p : Parity) {L : Type u} (hL : #L = Cardinal.aleph0) :
    (faceInvariantStdConfigs p L ⊂ legalAccessibleConfigs p L ∧
      legalAccessibleConfigs p L ⊆ stdConfigs p L) ∧
    ((∀ f₀ ∈ stdConfigs p L, ∀ f ∈ faceInvariantStdConfigs p L,
      IsAccessibleIn f₀ f (Ordinal.omega0 ^ 2)) ∧
      (fSolved : Config p .edgeless L) ∈ faceInvariantStdConfigs p L) ∧
    (∀ f : Config p .edgeless L, f.IsLegal → f ∉ stdConfigs p L →
      ∀ f₀ ∈ stdConfigs p L, ¬ IsAccessibleFrom f₀ f ∧ ¬ IsAccessibleFrom f f₀) :=
  have : Countable L := Cardinal.mk_le_aleph0_iff.mp hL.le
  have : Nonempty L := Cardinal.mk_ne_zero_iff.mp (by rw [hL]; exact aleph0_ne_zero)
  thm_inclusions p L

/-! ### 4. Section 5.3 Remark & Diagonal Cluster Realization -/

/-- Even-cube standardness criterion (`arXiv:2502.01650v1`, Section 5.3 Remark, lines 765–767):
on `Cell .even .edgeless L`, `f.IsStandard` reduces to legality and four cells of each color in
every cluster. -/
theorem isStandard_even_iff {L : Type u} (f : Config .even .edgeless L) :
    f.IsStandard ↔ f.IsLegal ∧
      ∀ c : Cell .even .edgeless L, (clusterPatternOf f c).HasFourPerColor := by
  rw [Labelling.isStandard_def]
  exact ⟨fun ⟨hl, h4, _⟩ ↦ ⟨hl, fun c ↦ h4 c (Cell.not_isCenter_even c)⟩,
    fun ⟨hl, h4⟩ ↦ ⟨hl, fun c _ ↦ h4 c, fun c hc ↦ absurd hc (Cell.not_isCenter_even c)⟩⟩

private theorem quarterTurn_face_fixes_center {p : Parity} {L : Type u} (ax : Axis) (sg : Sign)
    {d : Cell p .edgeless L} (hd : d.IsCenter) : quarterTurn ax sg.toExtCoord d = d := by
  cases p with
  | even => exact absurd hd (Cell.not_isCenter_even d)
  | odd =>
    by_cases hcoord : d.coord ax = sg.toExtCoord
    · have hax : d.face.axis = ax :=
        ((d.coord_edgeless_isExtreme_iff ax).mp (hcoord ▸ ExtCoord.isExtreme_toExtCoord sg)).symm
      rw [quarterTurn_apply_of_eq ax sg.toExtCoord hcoord, rotCell_center_eq_self hd hax]
    · exact quarterTurn_apply_of_ne ax sg.toExtCoord hcoord

private theorem isAccessibleFrom_of_finset_clusters {p : Parity} {L : Type u}
    (f : Config p .edgeless L) (hf : f.IsStandard) (T : Finset (Cell p .edgeless L)) :
    ∀ h : Config p .edgeless L, h.IsStandard → (∀ c₀ ∈ T, ¬ c₀.IsCenter) →
      (∀ d : Cell p .edgeless L, (∀ c₀ ∈ T, d ∉ clusterSet c₀) → h d = f d) →
      IsAccessibleFrom h f := by
  classical
  induction T using Finset.induction with
  | empty => exact fun h _ _ hagree ↦
      (funext fun d ↦ hagree d fun _ hc ↦ by simp at hc : h = f) ▸ isAccessibleFrom_refl f
  | @insert c₀ T' hc₀ ih =>
    intro h hh_std hnc hagree
    obtain ⟨c, ⟨hc_mem, hc_fur⟩, _⟩ :=
      existsUnique_inFrontUpperRight_clusterSet (hnc c₀ (Finset.mem_insert_self c₀ T'))
    have hc_def := (Cell.inFrontUpperRight_def c).mp hc_fur
    obtain ⟨α, hα⟩ := (ExtCoord.isInner_iff _).mp
      ((c.coord_edgeless_isInner_iff .x).mpr (by rw [hc_def.1]; decide))
    obtain ⟨β, hβ⟩ := (ExtCoord.isInner_iff _).mp
      ((c.coord_edgeless_isInner_iff .y).mpr (by rw [hc_def.1]; decide))
    obtain ⟨l, _, hl_in, hl_out⟩ := exists_finSeq_cluster_target
      ((Labelling.isStandard_def h).mp hh_std).1 ((Labelling.isStandard_def f).mp hf).1
      hc_mem hc_fur hα hβ (((Labelling.isStandard_def h).mp hh_std).2.1 c hc_def.2.2.2)
      (((Labelling.isStandard_def f).mp hf).2.1 c hc_def.2.2.2)
    let h' := (BasicSeq.ofList l).act h
    have hh'_std : h'.IsStandard := Labelling.IsStandard.preserved_of_isConvergentOver hh_std
      ((BasicSeq.isTwistFinite_ofList l).isUniversallyConvergent.isConvergentOver
        ((Labelling.isStandard_def h).mp hh_std).1)
    have hacc' := ih h' hh'_std (fun x hx ↦ hnc x (Finset.mem_insert_of_mem hx)) fun d hd ↦ by
      by_cases hdc₀ : d ∈ clusterSet c₀
      · exact hl_in d hdc₀
      · dsimp only [h']; rw [hl_out d hdc₀]
        exact hagree d fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hdc₀) (hd x)
    exact IsAccessibleFrom.trans ((isAccessibleFrom_def h h').mpr ⟨BasicSeq.ofList l, rfl⟩) hacc'

/-- Any standard configuration `f` agreeing with some `g ∈ faceInvariantStdConfigs p L` outside
finitely many clusters belongs to `legalAccessibleConfigs p L` (`arXiv:2502.01650v1`,
lines 772–773). -/
theorem isAccessible_of_finite_nonFaceInvariant {p : Parity} {L : Type u} [Countable L]
    {f g : Config p .edgeless L} (hf : f.IsStandard) (hg : g ∈ faceInvariantStdConfigs p L)
    (hfin : ∃ S : Finset (Cell p .edgeless L),
      ∀ c : Cell p .edgeless L, (∀ c₀ ∈ S, c ∉ clusterSet c₀) → f c = g c) :
    f ∈ legalAccessibleConfigs p L := by
  classical
  obtain ⟨S, hS⟩ := hfin
  let h : Config p .edgeless L := fun d ↦ if d.IsCenter then f d else g d
  have hf_leg := ((Labelling.isStandard_def f).mp hf).1
  have hg_leg := ((Labelling.isStandard_def g).mp hg.1).1
  have hh_leg : h.IsLegal := (Labelling.isLegal_def h).mpr fun d ↦ by
    dsimp only [h]; split_ifs
    · exact (Labelling.isLegal_def f).mp hf_leg d
    · exact (Labelling.isLegal_def g).mp hg_leg d
  have hh_std : h.IsStandard := (Labelling.isStandard_def h).mpr
    ⟨hh_leg, fun c hc ↦ (ClusterPattern.hasFourPerColor_def _).mpr fun col ↦ by
      have hpat : clusterPatternOf h c = clusterPatternOf g c := funext fun q ↦
        Option.some.inj ((eq_some_clusterPatternOf_of_isLegal hh_leg c q).symm.trans <| by
          have hq : h (q • c) = g (q • c) := by
            dsimp only [h]; simp [mt (OctaRot.isCenter_smul_iff q c).mp hc]
          exact hq.trans (eq_some_clusterPatternOf_of_isLegal hg_leg c q))
      rw [hpat]
      exact (ClusterPattern.hasFourPerColor_def _).mp
        (((Labelling.isStandard_def g).mp hg.1).2.1 c hc) col,
    fun c hc ↦ let ⟨rot, hrot⟩ := ((Labelling.isStandard_def f).mp hf).2.2 c hc
      ⟨rot, fun d hd ↦ by dsimp only [h]; simp [hd, hrot d hd]⟩⟩
  have hh_fti : h.IsFaceTwistInvariant := (Labelling.isFaceTwistInvariant_def h).mpr
    fun ax sg ↦ funext fun d ↦ by
      rw [permAct_apply]; by_cases hd : d.IsCenter
      · rw [perm_inv_eq (quarterTurn_face_fixes_center ax sg hd)]
      · have hd' : ¬ ((quarterTurn ax sg.toExtCoord)⁻¹ d).IsCenter := fun hc ↦ by
          have hq := quarterTurn_face_fixes_center ax sg hc
          rw [Equiv.Perm.inv_def, (quarterTurn ax sg.toExtCoord).apply_symm_apply] at hq
          exact hd (hq ▸ hc)
        have hfti_g := congrFun ((Labelling.isFaceTwistInvariant_def g).mp hg.2 ax sg) d
        dsimp only [h]; simp only [hd, hd', ↓reduceIte]; simpa [permAct_apply] using hfti_g
  obtain ⟨s₀, _, hs₀⟩ := (isAccessibleIn_def fSolved h (Ordinal.omega0 ^ 2)).mp
    (lemma_std_access isStandard_fSolved hh_std hh_fti)
  have hacc_hf := isAccessibleFrom_of_finset_clusters f hf (S.filter fun c₀ ↦ ¬ c₀.IsCenter) h
    hh_std (fun _ hc₀ ↦ (Finset.mem_filter.mp hc₀).2) fun d hd ↦ by
      by_cases hdc : d.IsCenter
      · dsimp only [h]; simp [hdc]
      · have hfg := hS d fun c₀ hc₀ hm ↦ if hc₀c : c₀.IsCenter then
          (hdc ((clusterSet_eq_centers_of_isCenter hc₀c).subset hm)).elim
          else hd c₀ (Finset.mem_filter.mpr ⟨hc₀, hc₀c⟩) hm
        dsimp only [h]; simp [hdc, hfg]
  exact ⟨(isAccessible_def f).mpr
    (IsAccessibleFrom.trans ((isAccessibleFrom_def fSolved h).mpr ⟨s₀, hs₀⟩) hacc_hf), hf_leg⟩

private noncomputable def setOrdEquiv {α : Type u} (S : Set α) : Set.Iio (#S).ord ≃ S := by
  classical
  have h1 : #(Set.Iio (#S).ord) = Cardinal.lift.{u + 1, u} #S := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  exact (Classical.choice (Cardinal.eq.mp (h1.trans (Cardinal.mk_uLift S).symm))).trans Equiv.ulift

private noncomputable def diagSliceSeq {p : Parity} {L : Type u} (a : SliceMoveType)
    (I : Set (Layer p L)) : BasicSeq p .edgeless L :=
  match a with
  | .id => BasicSeq.empty
  | .turn ax s dir =>
    { len := (#I).ord
      moves := fun i ↦ ⟨ax, .inner (s.actNeg (setOrdEquiv I i).1), if dir then .one else .three⟩ }

private theorem isTwistFinite_diagSliceSeq {p : Parity} {L : Type u} (a : SliceMoveType)
    (I : Set (Layer p L)) : (diagSliceSeq (p := p) a I).IsTwistFinite := by
  cases a with
  | id => exact BasicSeq.isTwistFinite_empty
  | turn ax s dir =>
    rw [BasicSeq.isTwistFinite_def]; intro t
    refine Set.Subsingleton.finite fun i₁ hi₁ i₂ hi₂ ↦ ?_
    have hm := congrArg BasicTwist.slice (hi₁.trans hi₂.symm)
    simp only [diagSliceSeq] at hm
    have heq : (setOrdEquiv I i₁).1 = (setOrdEquiv I i₂).1 := by
      simpa only [← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos] using
        congrArg s.actNeg (ExtCoord.inner.inj hm)
    exact (setOrdEquiv I).injective (Subtype.ext heq)

private theorem slice_fixes_diag_of_ne {p : Parity} {L : Type u} {x z : Layer p L}
    (hx : x.IsPos) (hz : z.IsPos) (hzx : z ≠ x) (a : SliceMoveType)
    {d : Cell p .edgeless L} (hd : d ∈ clusterSet (Cell.mkFront x x))
    {t : BasicTwist p .edgeless L} (ht : t ∈ (a.toList z : FinTwistSeq p .edgeless L)) :
    t.toPerm d = d := by
  obtain ⟨r₁, rfl⟩ := (Layer.isPos_iff_exists x).mp hx
  obtain ⟨r₂, rfl⟩ := (Layer.isPos_iff_exists z).mp hz
  have hr : r₂ ≠ r₁ := fun e ↦ hzx (e ▸ rfl)
  obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hd
  have hts : t.slice = .inner (.pos r₂) ∨ t.slice = .inner (.neg r₂) := by
    cases a with
    | id => simp at ht
    | turn _ s _ =>
      simp only [SliceMoveType.toList_turn, List.mem_singleton] at ht; rw [ht]; cases s <;> simp
  have hne : (g • Cell.mkFront (k := .edgeless) (.pos r₁) (.pos r₁)).coord t.axis ≠
      t.slice := fun heq ↦ by
    rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply] at heq
    have hflip := congrArg (g.flip t.axis).actNeg heq
    rw [← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos] at hflip
    let c₀ : Cell p .edgeless L := Cell.mkFront (.pos r₁) (.pos r₁)
    have hL : ∀ u : Axis, c₀.coord u ≠ .inner (.pos r₂) ∧ c₀.coord u ≠ .inner (.neg r₂) := fun
      | .x | .y => ⟨fun h ↦ hr (Layer.pos.inj (ExtCoord.inner.inj h)).symm, fun h ↦ (by cases h)⟩
      | .z => ⟨fun h ↦ (by cases h), fun h ↦ by cases h⟩
    have hL' := hflip ▸ hL (g.perm⁻¹ t.axis)
    cases hfl : g.flip t.axis <;> rcases hts with h | h <;> rw [hfl, h] at hL' <;> simp at hL'
  exact t.toPerm_apply_of_ne hne

private theorem diagSliceSeq_act_diag {p : Parity} {L : Type u} (a : SliceMoveType)
    (I : Set (Layer p L)) (hI : ∀ z ∈ I, z.IsPos) {x : Layer p L} (hx : x.IsPos)
    (f : Config p .edgeless L) :
    (x ∈ I → ∀ d ∈ clusterSet (Cell.mkFront x x),
      (diagSliceSeq a I).act f d = (BasicSeq.ofList (a.toList x)).act f d) ∧
    (x ∉ I → ∀ d ∈ clusterSet (Cell.mkFront x x),
      (diagSliceSeq a I).act f d = f d) := by
  refine ⟨fun hxI d hd ↦ ?_, fun hxI d hd ↦ ?_⟩
  · cases a with
    | id => simp [diagSliceSeq]
    | turn ax s dir =>
      let t₀ : BasicTwist p .edgeless L := ⟨ax, .inner (s.actNeg x), if dir then .one else .three⟩
      let seq := diagSliceSeq (p := p) (.turn ax s dir) I
      let i₀ : Set.Iio (#I).ord := (setOrdEquiv I).symm ⟨x, hxI⟩
      have hi₀ : i₀.1 < seq.len := i₀.2
      have hmove₀ : seq.moves ⟨i₀.1, hi₀⟩ = t₀ := by
        have hsub : (⟨i₀.1, hi₀⟩ : Set.Iio (#I).ord) = i₀ := Subtype.ext rfl
        change (⟨ax, .inner (s.actNeg (setOrdEquiv I ⟨i₀.1, hi₀⟩).1), _⟩ :
          BasicTwist p .edgeless L) = t₀
        rw [hsub, Equiv.apply_symm_apply]
      have hother : ∀ i : Set.Iio seq.len, i ≠ i₀ → ∀ w ∈ clusterSet (Cell.mkFront x x),
          (seq.moves i).toPerm w = w := fun i hne w hw ↦
        slice_fixes_diag_of_ne hx (hI _ (setOrdEquiv I i).2)
          (fun h ↦ hne ((setOrdEquiv I).eq_symm_apply.mpr (Subtype.ext h))) (.turn ax s dir) hw
          (by simp [seq, diagSliceSeq, SliceMoveType.toList_turn])
      have hpre : ∀ w ∈ clusterSet (Cell.mkFront x x), seq.trace f i₀.1 w = f w := fun w hw ↦ by
        have hpre' := seq.trace_eq_of_fixes_cell_on f w zero_le fun η hη _ hηi ↦
          hother ⟨η, hη⟩ (fun h ↦ ne_of_lt hηi (congrArg Subtype.val h)) w hw
        rwa [seq.trace_zero] at hpre'
      have hsucc : ∀ w ∈ clusterSet (Cell.mkFront x x),
          seq.trace f (i₀.1 + 1) w = permAct t₀.toPerm f w := fun w hw ↦ by
        rw [seq.trace_add_one_of_lt f hi₀, hmove₀, permAct_apply, permAct_apply]
        exact hpre (t₀.toPerm⁻¹ w)
          ((clusterSet_eq_iff.mpr hw) ▸ t₀.toPerm_inv ▸ t₀.inv.toPerm_mem_clusterSet w)
      have hpost : ∀ w ∈ clusterSet (Cell.mkFront x x),
          seq.trace f seq.len w = seq.trace f (i₀.1 + 1) w := fun w hw ↦
        seq.trace_eq_of_fixes_cell_on f w (Order.add_one_le_of_lt hi₀) fun η hη hle _ ↦
          hother ⟨η, hη⟩ (fun h ↦ not_lt_of_ge hle (congrArg Subtype.val h ▸ Order.lt_succ _)) w hw
      rw [seq.act_def, hpost d hd, hsucc d hd, SliceMoveType.toList_turn, BasicSeq.ofList_cons,
        BasicSeq.ofList_nil, BasicSeq.concat_empty, BasicSeq.act_singleton]
  · apply BasicSeq.act_eq_of_fixes_cell _ f d; intro i
    cases a with
    | id => exact ((not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ i.1)) i.2).elim
    | turn ax s dir =>
      exact slice_fixes_diag_of_ne hx (hI _ (setOrdEquiv I i).2)
        (fun h ↦ hxI (h ▸ (setOrdEquiv I i).2)) (.turn ax s dir) hd
        (by simp [diagSliceSeq, SliceMoveType.toList_turn])

private noncomputable def diagParallelStep {p : Parity} {L : Type u} (step : ClusterMoveStep)
    (I : Set (Layer p L)) : BasicSeq p .edgeless L :=
  ((diagSliceSeq step.1 I).concat (diagSliceSeq step.2.1 I)).concat
    (BasicSeq.ofList step.2.2.toList)

private noncomputable def diagParallelSeq {p : Parity} {L : Type u} :
    ClusterMoveTemplate → Set (Layer p L) → BasicSeq p .edgeless L
  | [], _ => BasicSeq.empty
  | step :: Ts, I => (diagParallelStep step I).concat (diagParallelSeq Ts I)

private theorem isTwistFinite_diagParallelSeq {p : Parity} {L : Type u}
    (T : ClusterMoveTemplate) (I : Set (Layer p L)) :
    (diagParallelSeq (p := p) T I).IsTwistFinite := by
  induction T with
  | nil => exact BasicSeq.isTwistFinite_empty
  | cons step _ ih =>
    exact (((isTwistFinite_diagSliceSeq step.1 I).concat
      (isTwistFinite_diagSliceSeq step.2.1 I)).concat
      (BasicSeq.isTwistFinite_ofList _)).concat ih

private theorem ofList_act_congr_cluster {p : Parity} {L : Type u} (l : FinTwistSeq p .edgeless L)
    (c : Cell p .edgeless L) {g₁ g₂ : Config p .edgeless L}
    (hg : ∀ d ∈ clusterSet c, g₁ d = g₂ d) :
    ∀ d ∈ clusterSet c, (BasicSeq.ofList l).act g₁ d = (BasicSeq.ofList l).act g₂ d := by
  intro d hd; rw [act_ofList_eq_permAct, act_ofList_eq_permAct, permAct_apply, permAct_apply]
  apply hg; induction l with
  | nil => simpa using hd
  | cons t ts ih =>
    rw [finSeqPerm_cons, mul_inv_rev, Equiv.Perm.mul_apply, ← BasicTwist.toPerm_inv]
    exact (clusterSet_eq_iff.mpr ih) ▸ t.inv.toPerm_mem_clusterSet _

private theorem diagParallelSeq_act_diag {p : Parity} {L : Type u}
    {π : Equiv.Perm OctaRot} {T : ClusterMoveTemplate}
    (hsol : IsClusterMovePermSolution.{u} (p := p) π T)
    (I : Set (Layer p L)) (hI : ∀ z ∈ I, z.IsPos) {x : Layer p L} (hx : x.IsPos)
    (f : Config p .edgeless L) :
    (x ∈ I → ∀ g : OctaRot, (diagParallelSeq T I).act f (g • Cell.mkFront x x) =
      f ((π⁻¹ g) • Cell.mkFront x x)) ∧
    (x ∉ I → ∀ d ∈ clusterSet (Cell.mkFront x x), (diagParallelSeq T I).act f d = f d) := by
  have hgen : ∀ (T₀ : ClusterMoveTemplate)
      (projX projY : ClusterMoveStep → FinTwistSeq p .edgeless L) (f₀ : Config p .edgeless L),
      (∀ (step : ClusterMoveStep) (g : Config p .edgeless L) (d : Cell p .edgeless L),
        d ∈ clusterSet (Cell.mkFront x x) →
        (diagSliceSeq step.1 I).act g d = (BasicSeq.ofList (projX step)).act g d) →
      (∀ (step : ClusterMoveStep) (g : Config p .edgeless L) (d : Cell p .edgeless L),
        d ∈ clusterSet (Cell.mkFront x x) →
        (diagSliceSeq step.2.1 I).act g d = (BasicSeq.ofList (projY step)).act g d) →
      ∀ d ∈ clusterSet (Cell.mkFront x x), (diagParallelSeq T₀ I).act f₀ d =
        (BasicSeq.ofList (T₀.flatMap fun s ↦ projX s ++ projY s ++ s.2.2.toList)).act f₀ d := by
    intro T₀ projX projY f₀ hX hY
    induction T₀ generalizing f₀ with
    | nil => intro d _; rw [diagParallelSeq, BasicSeq.act_empty, List.flatMap_nil,
        BasicSeq.ofList_nil, BasicSeq.act_empty]
    | cons step Ts ih =>
      intro d hd
      rw [diagParallelSeq, BasicSeq.act_concat, ih ((diagParallelStep step I).act f₀) d hd,
        List.flatMap_cons, BasicSeq.ofList_append, BasicSeq.act_concat]
      refine ofList_act_congr_cluster _ _ (fun u hu ↦ ?_) d hd
      rw [diagParallelStep, BasicSeq.act_concat, BasicSeq.act_concat, BasicSeq.ofList_append,
        BasicSeq.ofList_append, BasicSeq.act_concat, BasicSeq.act_concat]
      refine ofList_act_congr_cluster step.2.2.toList _ (fun w hw ↦ ?_) u hu
      rw [hY step _ w hw]
      exact ofList_act_congr_cluster (projY step) _ (fun v hv ↦ hX step _ v hv) w hw
  have hx_nn : x.IsNonneg := by rw [Layer.isNonneg_def]; rw [Layer.isPos_def] at hx; omega
  refine ⟨fun hxI g ↦ ?_, fun hxI d hd ↦ ?_⟩
  · have hact := hgen T (fun s ↦ s.1.toList x) (fun s ↦ s.2.1.toList x) f
      (fun s g ↦ (diagSliceSeq_act_diag s.1 I hI hx g).1 hxI)
      (fun s g ↦ (diagSliceSeq_act_diag s.2.1 I hI hx g).1 hxI) _ (smul_mem_clusterSet g _)
    have hinst : (T.flatMap fun s : ClusterMoveStep ↦
        (s.1.toList x : FinTwistSeq p .edgeless L) ++ s.2.1.toList x ++ s.2.2.toList) =
        T.instantiate x x := by rw [ClusterMoveTemplate.instantiate_def]
    rw [hact, hinst, act_ofList_eq_permAct, permAct_apply]
    exact congrArg f <| perm_inv_eq <| by rw [hsol.perm_eq x x hx hx_nn (π⁻¹ g)]; simp
  · have hact := hgen T (fun _ ↦ []) (fun _ ↦ []) f
      (fun s g w hw ↦ by
        rw [(diagSliceSeq_act_diag s.1 I hI hx g).2 hxI w hw, BasicSeq.ofList_nil,
          BasicSeq.act_empty])
      (fun s g w hw ↦ by
        rw [(diagSliceSeq_act_diag s.2.1 I hI hx g).2 hxI w hw, BasicSeq.ofList_nil,
          BasicSeq.act_empty]) d hd
    have hinst : (T.flatMap fun s : ClusterMoveStep ↦
        ([] : FinTwistSeq p .edgeless L) ++ [] ++ s.2.2.toList) = T.instantiateFaceOnly := by
      rw [ClusterMoveTemplate.instantiateFaceOnly_def]; simp
    rw [hact, hinst, act_ofList_eq_permAct, permAct_apply, (hsol.subseq_id x x).2.2]; rfl

private noncomputable def diagFoldSeq {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (I_of : alternatingGroup OctaRot → Set (Layer p L)) :
    List (alternatingGroup OctaRot) → BasicSeq p .edgeless L
  | [] => BasicSeq.empty
  | π :: πs => (diagParallelSeq (T_of π) (I_of π)).concat (diagFoldSeq T_of I_of πs)

private theorem isTwistFinite_diagFoldSeq {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (I_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) : (diagFoldSeq T_of I_of l).IsTwistFinite := by
  induction l with
  | nil => exact BasicSeq.isTwistFinite_empty
  | cons _ _ ih => exact (isTwistFinite_diagParallelSeq _ _).concat ih

private theorem diagFoldSeq_preserves_diag {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (hsol : ∀ π : alternatingGroup OctaRot, IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π))
    (I_of : alternatingGroup OctaRot → Set (Layer p L))
    (hI : ∀ π, ∀ z ∈ I_of π, z.IsPos) {x : Layer p L} (hx : x.IsPos)
    (l : List (alternatingGroup OctaRot)) (hout : ∀ π ∈ l, x ∉ I_of π)
    (f : Config p .edgeless L) :
    ∀ d ∈ clusterSet (Cell.mkFront x x), (diagFoldSeq T_of I_of l).act f d = f d := by
  induction l generalizing f with
  | nil => intro d _; rw [diagFoldSeq, BasicSeq.act_empty]
  | cons π πs ih =>
    intro d hd
    rw [diagFoldSeq, BasicSeq.act_concat,
      ih (fun π' hπ' ↦ hout π' (List.mem_cons_of_mem _ hπ')) _ d hd]
    exact (diagParallelSeq_act_diag (hsol π) (I_of π) (hI π) hx f).2
      (hout π List.mem_cons_self) d hd

private theorem diagFoldSeq_solves_diag {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (hsol : ∀ π : alternatingGroup OctaRot, IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π))
    (I_of : alternatingGroup OctaRot → Set (Layer p L))
    (hI : ∀ π, ∀ z ∈ I_of π, z.IsPos) {x : Layer p L} (hx : x.IsPos)
    {l : List (alternatingGroup OctaRot)} (hl_nd : l.Nodup)
    {π₀ : alternatingGroup OctaRot} (hπ₀ : π₀ ∈ l) (hx₀ : x ∈ I_of π₀)
    (hout : ∀ π ∈ l, π ≠ π₀ → x ∉ I_of π) (f : Config p .edgeless L) :
    ∀ g : OctaRot, (diagFoldSeq T_of I_of l).act f (g • Cell.mkFront x x) =
      f ((π₀.1⁻¹ g) • Cell.mkFront x x) := by
  induction l generalizing f with
  | nil => cases hπ₀
  | cons π πs ih =>
    intro g
    have hnd' := List.nodup_cons.mp hl_nd
    rw [diagFoldSeq, BasicSeq.act_concat]
    by_cases hπ : π = π₀
    · subst hπ
      rw [diagFoldSeq_preserves_diag T_of hsol I_of hI hx πs
        (fun π' hπ' ↦ hout π' (List.mem_cons_of_mem _ hπ') (fun e ↦ hnd'.1 (e ▸ hπ'))) _ _
        (smul_mem_clusterSet g _)]
      exact (diagParallelSeq_act_diag (hsol π) (I_of π) (hI π) hx f).1 hx₀ g
    · have hπ₀' : π₀ ∈ πs := (List.mem_cons.mp hπ₀).resolve_left (Ne.symm hπ)
      rw [ih hnd'.2 hπ₀' (fun π' hπ' ↦ hout π' (List.mem_cons_of_mem _ hπ')) _ g]
      exact (diagParallelSeq_act_diag (hsol π) (I_of π) (hI π) hx f).2
        (hout π List.mem_cons_self hπ) _ (smul_mem_clusterSet _ _)

/-- **Arbitrary diagonal cluster realization** (`arXiv:2502.01650v1`, Section 5.3, lines
772–785): for any parity `p`, any index type `L : Type u`, and any family `h : L → ClusterPattern`
of 4-per-color patterns, there exists a legal accessible configuration realizing `h r` on every
diagonal cluster `Cell.mkFront (.pos r) (.pos r)`. -/
theorem exists_accessible_diagonal_patterns (p : Parity) (L : Type u) (h : L → ClusterPattern)
    (hh : ∀ r : L, (h r).HasFourPerColor) :
    ∃ f ∈ legalAccessibleConfigs p L,
      ∀ r : L, ∀ g : OctaRot, f (g • Cell.mkFront (.pos r) (.pos r)) = some (h r g) := by
  classical
  let altList := (Finset.univ : Finset (alternatingGroup OctaRot)).toList
  let T_of : alternatingGroup OctaRot → ClusterMoveTemplate :=
    fun π ↦ (exists_clusterMovePerm_of_alternating.{u} (p := p) π.1 π.2).choose
  have hsol : ∀ π : alternatingGroup OctaRot,
      IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π) :=
    fun π ↦ (exists_clusterMovePerm_of_alternating.{u} (p := p) π.1 π.2).choose_spec.2
  let ex (r : L) :=
    exists_alternating_of_hasFourPerColor_pair hasFourPerColor_solvedClusterPattern (hh r)
  let matchAlt : L → alternatingGroup OctaRot := fun r ↦ ⟨(ex r).choose, (ex r).choose_spec.1⟩
  let I_of : alternatingGroup OctaRot → Set (Layer p L) := fun π ↦
    {x : Layer p L | ∃ r : L, x = .pos r ∧ matchAlt r = π}
  have hI : ∀ π, ∀ z ∈ I_of π, z.IsPos := by
    rintro _ _ ⟨r, rfl, _⟩; exact of_eq_true (Layer.isPos_pos r)
  let seq := diagFoldSeq T_of I_of altList
  have hf_leg : (seq.act fSolved).IsLegal := (BasicSeq.isConvergentOver_def _ _).mp
    ((isTwistFinite_diagFoldSeq T_of I_of altList).isUniversallyConvergent.isConvergentOver
      isLegal_fSolved)
  refine ⟨seq.act fSolved, ⟨(isAccessible_def _).mpr ((isAccessibleFrom_def _ _).mpr ⟨seq, rfl⟩),
    hf_leg⟩, fun r g ↦ ?_⟩
  have hsol_diag := diagFoldSeq_solves_diag T_of hsol I_of hI (of_eq_true (Layer.isPos_pos r))
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ (matchAlt r))) ⟨r, rfl, rfl⟩
    (fun _ _ hne ⟨r', hr', hm'⟩ ↦ by rcases Layer.pos_injective hr' with rfl; exact hne hm'.symm)
    fSolved g
  have hfur : (Cell.mkFront (p := p) (k := .edgeless) (.pos r) (.pos r)).InFrontUpperRight :=
    (Cell.inFrontUpperRight_def _).mpr ⟨rfl, (ExtCoord.isPos_inner (.pos r)).mpr
      (of_eq_true (Layer.isPos_pos r)), (ExtCoord.isNonneg_inner (.pos r)).mpr
      (Layer.isNonneg_pos r), fun hc ↦ by
        have hz := hc .x (by simp); simp [Layer.isZero_def] at hz⟩
  rw [hsol_diag, fSolved_smul_of_inFrontUpperRight hfur]
  exact congrArg some ((ex r).choose_spec.2 g)

end Papers.arxiv_2502_01650
