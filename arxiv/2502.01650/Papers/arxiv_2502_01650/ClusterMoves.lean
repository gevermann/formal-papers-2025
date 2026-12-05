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

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group
public import Papers.arxiv_2502_01650.TransfiniteSeq

/-!
# Infinitary Rubik's Cubes: Cluster Parity, Cluster Move Solutions, and Single-Cluster Solvability

Section 5 (part 1) of Tisdell (`arXiv:2502.01650v1`) under standard Lean axioms: Observation 12,
Observation 13 (`obs:four`) with $A_{24}$ parity, cluster move solutions (`universalClusterSteps`),
and Schütze's 3-cycle proving single-cluster solvability (Lemma 14).

## Main declarations
* `Papers.arxiv_2502_01650.exists_convergentOver_fSolved_sq_not_convergent`: Observation 12.
* `Papers.arxiv_2502_01650.natCard_color_in_cluster_eq_four`: Observation 13 (`obs:four`).
* `Papers.arxiv_2502_01650.ClusterPattern`, `Papers.arxiv_2502_01650.solvedClusterPattern`,
  `Papers.arxiv_2502_01650.ClusterPattern.HasFourPerColor`,
  `Papers.arxiv_2502_01650.ClusterPattern.hasFourPerColor_iff_exists_alternating`.
* `Papers.arxiv_2502_01650.FaceMoveType`, `Papers.arxiv_2502_01650.SliceMoveType`,
  `Papers.arxiv_2502_01650.ClusterMoveStep`, `Papers.arxiv_2502_01650.ClusterMoveTemplate`,
  `Papers.arxiv_2502_01650.IsClusterMoveSolution`.
* `Papers.arxiv_2502_01650.schutzeTemplate`, `Papers.arxiv_2502_01650.universalClusterSteps`,
  `Papers.arxiv_2502_01650.exists_clusterMoveSolution_of_hasFourPerColor`,
  `Papers.arxiv_2502_01650.lemma_cluster_solution`: Schütze's 3-cycle and Lemma 14.

## Source correspondence
* `sec:edgeless_algorithm` (`arXiv:2502.01650v1`, Section 5, lines 326–332): Observation 12.
* `obs:four` (`arXiv:2502.01650v1`, Section 5, lines 344–353): Observation 13 and $A_{24}$ parity.
* `lemma:cluster_solution`, `eq:3-cycle-seq` (`arXiv:2502.01650v1`, Section 5, lines 355–548,
  576–578): Lemma 14, Schütze's 3-cycle, cluster move solutions, and universal step bound.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_01650

universe u

private theorem perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  change (σ⁻¹ * σ) x = x; rw [inv_mul_cancel]; rfl
private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x; rw [mul_inv_cancel]; rfl
private theorem perm_inv_eq {α : Type*} {σ : Equiv.Perm α} {x y : α} (h : σ y = x) :
    σ⁻¹ x = y := by rw [← h, perm_inv_apply]

/-! ### 1. Observation 12: Non-Closure of Convergence Over `fSolved` -/

private def obs12FrontSeq {p : Parity} {L : Type u} : BasicSeq p .edgeless L :=
  ⟨Ordinal.omega0, fun _ => ⟨.z, .posInf, .one⟩⟩

private theorem obs12FrontSeq_trace_nat {p : Parity} {L : Type u} (f₀ : Config p .edgeless L)
    (n : ℕ) : (obs12FrontSeq (p := p) (L := L)).trace f₀ (n : Ordinal.{u}) =
      permAct ((quarterTurn .z .posInf) ^ n) f₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : Ordinal.{u}) < (obs12FrontSeq (p := p) (L := L)).len :=
      Ordinal.natCast_lt_omega0 n
    have ht : ((obs12FrontSeq (p := p) (L := L)).moves ⟨n, hn⟩).toPerm = quarterTurn .z .posInf :=
      by simp [obs12FrontSeq, BasicTwist.toPerm_def]
    rw [show ((n + 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 1 by norm_cast,
      BasicSeq.trace_add_one_of_lt _ _ hn, ih, ht, ← permAct_mul, ← pow_succ']

private theorem obs12FrontSeq_act_fSolved {p : Parity} {L : Type u} :
    (obs12FrontSeq (p := p) (L := L)).act fSolved = fSolved := by
  have hq : permAct (quarterTurn .z .posInf : Equiv.Perm (Cell p .edgeless L)) fSolved =
      fSolved := by
    funext c; rw [permAct_apply, fSolved_apply, fSolved_apply]
    have hfwd : ∀ d : Cell p .edgeless L, (quarterTurn .z .posInf d).face = d.face := fun d => by
      by_cases h : d.coord .z = .posInf
      · rw [quarterTurn_apply_of_eq .z .posInf h, rotCell_face]
        have hax := (d.coord_edgeless_isExtreme_iff .z).mp (h ▸ ExtCoord.isExtreme_posInf)
        rcases hf : d.face with ⟨ax, sg⟩; rw [hf] at hax; subst hax; exact rotFace_self_axis .z sg
      · rw [quarterTurn_apply_of_ne .z .posInf h]
    rw [← hfwd ((quarterTurn .z .posInf)⁻¹ c), perm_apply_inv]
  have hqn : ∀ n : ℕ, permAct ((quarterTurn .z .posInf) ^ n) (fSolved : Config p .edgeless L) =
      fSolved := fun n => by
    induction n with | zero => simp | succ n ih => rw [pow_succ, permAct_mul, hq, ih]
  funext c; rw [BasicSeq.act_def]; change obs12FrontSeq.trace fSolved Ordinal.omega0 c = fSolved c
  rw [BasicSeq.trace_limit _ _ Ordinal.isSuccLimit_omega0 c, fSolved_apply,
    limitCellVal_eq_some_iff]
  refine ⟨0, Ordinal.isSuccLimit_omega0.pos, fun ξ hξ _ => ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ; rw [obs12FrontSeq_trace_nat, hqn n, fSolved_apply]

/-- **Observation 12** (`arXiv:2502.01650v1`, lines 326–332): on $\mathcal{Q}_L$ (`Nonempty L`),
some `s` convergent over `fSolved` has `s ^ 2` divergent over `fSolved`. -/
theorem exists_convergentOver_fSolved_sq_not_convergent {p : Parity} {L : Type u} [Nonempty L] :
    ∃ s : BasicSeq p .edgeless L,
      s.IsConvergentOver fSolved ∧ ¬ (s ^ 2).IsConvergentOver fSolved := by
  obtain ⟨r₀⟩ := ‹Nonempty L›; let tSlice : BasicTwist p .edgeless L := ⟨.x, .inner (.pos r₀), .one⟩
  let s : BasicSeq p .edgeless L := obs12FrontSeq.concat (BasicSeq.singleton tSlice)
  let f₁ : Config p .edgeless L := permAct tSlice.toPerm fSolved
  have hs_act : s.act fSolved = f₁ := by
    dsimp only [s, f₁]; rw [BasicSeq.act_concat, BasicSeq.act_singleton, obs12FrontSeq_act_fSolved]
  refine ⟨s, (BasicSeq.isConvergentOver_def _ _).mpr
    (hs_act ▸ (isLegal_permAct_iff _ _).mpr isLegal_fSolved), ?_⟩
  rw [BasicSeq.isConvergentOver_def, sq, BasicSeq.act_mul, hs_act]
  change ¬ ((obs12FrontSeq.concat (BasicSeq.singleton tSlice)).act f₁).IsLegal
  rw [BasicSeq.act_concat, BasicSeq.act_singleton, isLegal_permAct_iff, Labelling.isLegal_def]
  push Not; let c₀ : Cell p .edgeless L := Cell.mkFront (.pos r₀) (.neg r₀)
  refine ⟨c₀, ?_⟩; rw [BasicSeq.act_def]; change obs12FrontSeq.trace f₁ Ordinal.omega0 c₀ = none
  rw [BasicSeq.trace_limit _ _ Ordinal.isSuccLimit_omega0 c₀, limitCellVal_eq_none_iff]
  intro col α hα; obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hα
  have ht : tSlice.toPerm = quarterTurn .x (.inner (.pos r₀)) := by
    simp [tSlice, BasicTwist.toPerm_def]
  have hc₀_blue : f₁ c₀ = some .blue := by
    dsimp only [f₁]; rw [permAct_apply, ht, quarterTurn_inv_eq_pow_three,
      quarterTurn_pow_of_eq .x (.inner (.pos r₀)) 3 (by simp [c₀]), fSolved_apply]
    have hface : (((rotCell .x) ^ 3) c₀).face = Face.up := by
      change (rotCell .x (rotCell .x (rotCell .x c₀))).face = Face.up
      dsimp only [c₀]; rw [rotCell_face, rotCell_face, rotCell_face, Cell.mkFront_face]; decide
    rw [hface, faceColor_up]
  let d₂ : Cell p .edgeless L := Cell.mkFront (.neg r₀) (.pos r₀)
  have hd₂_inv : ((quarterTurn .z .posInf) ^ 2)⁻¹ c₀ = d₂ := perm_inv_eq <| by
    rw [quarterTurn_pow_of_eq .z .posInf 2 (by simp [d₂])]; apply Cell.ext_coord_edgeless; ext i
    change (rotCell .z (rotCell .z d₂)).coord i = c₀.coord i; cases i <;> simp [d₂, c₀]
  have hd₂_white : f₁ d₂ = some .white := by
    dsimp only [f₁]; rw [permAct_apply, ht,
      perm_inv_eq (quarterTurn_apply_of_ne _ _ (by simp [d₂])),
      fSolved_apply, Cell.mkFront_face, faceColor_front]
  by_cases hcol : col = .blue
  · subst hcol; refine ⟨((4 * m + 2 : ℕ) : Ordinal.{u}), Ordinal.natCast_lt_omega0 _,
      Nat.cast_le.mpr (by omega), ?_⟩
    rw [obs12FrontSeq_trace_nat, pow_add, pow_mul, quarterTurn_pow_four, one_pow, one_mul,
      permAct_apply, hd₂_inv, hd₂_white]; decide
  · refine ⟨((4 * m : ℕ) : Ordinal.{u}), Ordinal.natCast_lt_omega0 _,
      Nat.cast_le.mpr (by omega), ?_⟩
    rw [obs12FrontSeq_trace_nat, pow_mul, quarterTurn_pow_four, one_pow, permAct_one, hc₀_blue]
    exact fun h => hcol (Option.some.inj h).symm

/-! ### 2. Observation 13: Color Multiplicity Four & Even-Permutation Reduction -/

private theorem card_octaRot_actFace_eq_four :
    ∀ f₁ f₂ : Face, (Finset.univ.filter fun g : OctaRot => g.actFace f₁ = f₂).card = 4 := by decide

private theorem card_trace_fSolved_color_le_four {p : Parity} {k : CubeKind} {L : Type u}
    (s : BasicSeq p k L) {c : Cell p k L} (hc : ¬ c.IsCenter) (col : CubeColor) (η : Ordinal.{u}) :
    (Finset.univ.filter fun g : OctaRot => s.trace fSolved η (g • c) = some col).card ≤ 4 := by
  refine Ordinal.limitRecOn η ?_ (fun ξ ih => ?_) (fun l hl ih => ?_)
  · rw [BasicSeq.trace_zero, show (Finset.univ.filter fun g : OctaRot =>
        fSolved (g • c) = some col) = Finset.univ.filter fun g : OctaRot =>
        g.actFace c.face = colorFace col from Finset.ext fun g => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fSolved_apply, Option.some.injEq,
        OctaRot.smul_cell_face, ← faceColorEquiv_apply, ← faceColorEquiv_symm_apply]
      exact ⟨fun h => h ▸ (faceColorEquiv.symm_apply_apply _).symm,
        fun h => h.symm ▸ faceColorEquiv.apply_symm_apply _⟩, card_octaRot_actFace_eq_four]
  · by_cases hξ : ξ < s.len
    · rw [BasicSeq.trace_add_one_of_lt _ _ hξ]
      let σ : Equiv.Perm (Cell p k L) := (s.moves ⟨ξ, hξ⟩).inv.toPerm
      have hmem : ∀ g : OctaRot, σ (g • c) ∈ clusterSet c := fun g =>
        (clusterSet_smul g c) ▸ BasicTwist.toPerm_mem_clusterSet (s.moves ⟨ξ, hξ⟩).inv (g • c)
      let φ : OctaRot → OctaRot := fun g => (octaRotEquivClusterSet hc).symm ⟨σ (g • c), hmem g⟩
      have hφ : ∀ g : OctaRot, φ g • c = σ (g • c) := fun g =>
        congrArg Subtype.val ((octaRotEquivClusterSet hc).apply_symm_apply ⟨σ (g • c), hmem g⟩)
      refine le_trans (Finset.card_le_card_of_injOn φ (fun g hg => ?_) fun g₁ _ g₂ _ h => ?_) ih
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, permAct_apply,
          ← BasicTwist.toPerm_inv] at hg ⊢; rwa [hφ]
      · have h1 := congrArg (fun x : OctaRot => x • c) h; simp only [hφ] at h1
        exact OctaRot.smul_left_cancel_of_not_isCenter hc (σ.injective h1)
    · rw [BasicSeq.trace_add_one_of_ge _ _ (le_of_not_gt hξ)]; exact ih
  · classical
    let F := Finset.univ.filter fun g : OctaRot => s.trace fSolved l (g • c) = some col
    have hex : ∀ g ∈ F, ∃ α < l, ∀ ξ < l, α ≤ ξ → s.trace fSolved ξ (g • c) = some col := by
      intro g hg; have hg' := (Finset.mem_filter.mp hg).2
      rwa [BasicSeq.trace_limit _ _ hl (g • c), limitCellVal_eq_some_iff] at hg'
    let αOf : OctaRot → Ordinal.{u} := fun g => if hg : g ∈ F then (hex g hg).choose else 0
    have hsup_lt : F.sup αOf < l :=
      (Finset.sup_lt_iff hl.pos).mpr fun g hg => by simp [αOf, hg, (hex g hg).choose_spec.1]
    have hsub : F ⊆ Finset.univ.filter fun g : OctaRot =>
        s.trace fSolved (F.sup αOf) (g • c) = some col := fun g hg =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, (hex g hg).choose_spec.2 _ hsup_lt
        (by simpa [αOf, hg] using Finset.le_sup (f := αOf) hg)⟩
    exact le_trans (Finset.card_le_card hsub) (ih (F.sup αOf) hsup_lt)

private theorem card_octaRot_color_eq_four {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} (hacc : IsAccessible f) (hleg : f.IsLegal) {c : Cell p k L}
    (hc : ¬ c.IsCenter) (col : CubeColor) :
    (Finset.univ.filter fun g : OctaRot => f (g • c) = some col).card = 4 := by
  rw [isAccessible_def, isAccessibleFrom_def] at hacc; rw [Labelling.isLegal_def] at hleg
  obtain ⟨s, rfl⟩ := hacc
  let F : CubeColor → Finset OctaRot := fun γ =>
    Finset.univ.filter fun g : OctaRot => s.act fSolved (g • c) = some γ
  have hle : ∀ γ : CubeColor, (F γ).card ≤ 4 := fun γ => by
    dsimp only [F]; rw [BasicSeq.act_def]; exact card_trace_fSolved_color_le_four s hc γ s.len
  have hbi : Finset.biUnion Finset.univ F = Finset.univ := by
    ext g; simp [F, Option.ne_none_iff_exists'.mp (hleg (g • c))]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset CubeColor)) F := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun g hg₁ hg₂ => hne <| Option.some.inj <|
      ((Finset.mem_filter.mp hg₁).2).symm.trans (Finset.mem_filter.mp hg₂).2
  have hsum : ∑ γ : CubeColor, (F γ).card = 24 := by
    rw [← OctaRot.card, ← Finset.card_univ, ← hbi, Finset.card_biUnion hdisj]
  by_contra hne4
  have hlt := Finset.sum_lt_sum (fun γ _ => hle γ)
    ⟨col, Finset.mem_univ col, lt_of_le_of_ne (hle col) hne4⟩
  have hsum24 : (∑ _γ : CubeColor, 4) = 24 := by simp
  omega

/-- **Observation 13** (`obs:four`, `arXiv:2502.01650v1`, lines 344–351): in every legal
accessible configuration `f`, each non-center `clusterSet c` has 4 cells per color. -/
theorem natCard_color_in_cluster_eq_four {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} (hacc : IsAccessible f) (hleg : f.IsLegal) {c : Cell p k L}
    (hc : ¬ c.IsCenter) (col : CubeColor) : Nat.card {d : clusterSet c | f d.1 = some col} = 4 := by
  rw [← Nat.card_congr ((octaRotEquivClusterSet hc).subtypeEquiv fun _ => Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_octaRot_color_eq_four hacc hleg hc col

/-- Color pattern on `OctaRot` representing a non-center cluster parameterized from $\mathcal{D}$.
-/
abbrev ClusterPattern : Type := OctaRot → CubeColor
/-- Cluster pattern of the solved configuration `fSolved` relative to `Face.front`. -/
def solvedClusterPattern : ClusterPattern := fun g => faceColor (g.actFace Face.front)
theorem fSolved_smul_of_inFrontUpperRight {p : Parity} {k : CubeKind} {L : Type u}
    {c : Cell p k L} (hc : c.InFrontUpperRight) (g : OctaRot) :
    fSolved (g • c) = some (solvedClusterPattern g) := by
  rw [Cell.inFrontUpperRight_def] at hc; rw [fSolved_apply, OctaRot.smul_cell_face, hc.1]; rfl
/-- Extracts the `ClusterPattern` of `f` around `c` (agreeing with `f` when `f.IsLegal`). -/
def clusterPatternOf {p : Parity} {k : CubeKind} {L : Type u}
    (f : Config p k L) (c : Cell p k L) : ClusterPattern := fun g => (f (g • c)).getD .white
theorem eq_some_clusterPatternOf_of_isLegal {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} (hleg : f.IsLegal) (c : Cell p k L) (g : OctaRot) :
    f (g • c) = some (clusterPatternOf f c g) := by
  rw [Labelling.isLegal_def] at hleg; unfold clusterPatternOf
  cases h : f (g • c) with | none => exact absurd h (hleg (g • c)) | some _ => rfl
/-- Predicate stating that `h : ClusterPattern` assigns each of the 6 colors to 4 elements. -/
def ClusterPattern.HasFourPerColor (h : ClusterPattern) : Prop :=
  ∀ col : CubeColor, (Finset.univ.filter fun g : OctaRot => h g = col).card = 4
theorem ClusterPattern.hasFourPerColor_def (h : ClusterPattern) : h.HasFourPerColor ↔
    ∀ col : CubeColor, (Finset.univ.filter fun g : OctaRot => h g = col).card = 4 := Iff.rfl
theorem hasFourPerColor_solvedClusterPattern : solvedClusterPattern.HasFourPerColor := by
  unfold ClusterPattern.HasFourPerColor; decide
theorem hasFourPerColor_clusterPatternOf {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} (hacc : IsAccessible f) (hleg : f.IsLegal) {c : Cell p k L}
    (hc : ¬ c.IsCenter) : (clusterPatternOf f c).HasFourPerColor := fun col => by
  rw [show (Finset.univ.filter fun g : OctaRot => clusterPatternOf f c g = col) =
      Finset.univ.filter fun g : OctaRot => f (g • c) = some col from Finset.ext fun g => by
    simp [eq_some_clusterPatternOf_of_isLegal hleg c g], card_octaRot_color_eq_four hacc hleg hc _]

/-- Even-permutation reduction (`arXiv:2502.01650v1`, line 353): `h.HasFourPerColor` holds iff
`h` is obtained from `solvedClusterPattern` via an even permutation in $A_{24}$. -/
theorem ClusterPattern.hasFourPerColor_iff_exists_alternating (h : ClusterPattern) :
    h.HasFourPerColor ↔
      ∃ π ∈ alternatingGroup OctaRot, ∀ g : OctaRot, h g = solvedClusterPattern (π⁻¹ g) := by
  constructor
  · intro hh
    have hfib : ∀ col : CubeColor,
        Nonempty ({g : OctaRot // h g = col} ≃ {g : OctaRot // solvedClusterPattern g = col}) :=
      fun col => ⟨Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype, hh col,
          hasFourPerColor_solvedClusterPattern col])⟩
    let τ : Equiv.Perm OctaRot := Equiv.ofFiberEquiv fun col => Classical.choice (hfib col)
    have hτ : ∀ g : OctaRot, solvedClusterPattern (τ g) = h g := Equiv.ofFiberEquiv_map _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hpos | hneg
    · exact ⟨τ⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_inv, hpos, inv_one],
        fun g => by rw [inv_inv, hτ]⟩
    · have hswap : ∀ x : OctaRot,
          solvedClusterPattern (Equiv.swap 1 (axisOctaRot .z) x) = solvedClusterPattern x := by
        decide
      let τ' : Equiv.Perm OctaRot := Equiv.swap 1 (axisOctaRot .z) * τ
      have hsign' : Equiv.Perm.sign τ' = 1 := by
        rw [map_mul, Equiv.Perm.sign_swap (by decide), hneg]; decide
      exact ⟨τ'⁻¹, by rw [Equiv.Perm.mem_alternatingGroup, map_inv, hsign', inv_one],
        fun g => by rw [inv_inv]; exact (hswap (τ g)).trans (hτ g) |>.symm⟩
  · rintro ⟨π, _, hπ⟩ col
    have hbij : (Finset.univ.filter fun g : OctaRot => h g = col).card =
        (Finset.univ.filter fun g : OctaRot => solvedClusterPattern g = col).card :=
      Finset.card_bij (fun g _ => π⁻¹ g)
        (fun g hg => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; rwa [← hπ g])
        (fun _ _ _ _ heq => π⁻¹.injective heq)
        (fun g hg => ⟨π g, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rwa [hπ (π g), perm_inv_apply], perm_inv_apply π g⟩)
    rw [hbij, hasFourPerColor_solvedClusterPattern col]

/-! ### 3. Cluster Move Types, Templates, and Cluster Move Solutions -/

/-- The 13 types of face moves $F_c$ (`arXiv:2502.01650v1`, line 527). -/
inductive FaceMoveType : Type
  | id : FaceMoveType | turn (face : Face) (dir : Bool) : FaceMoveType
  deriving DecidableEq, Repr

namespace FaceMoveType
/-- Finite enumeration of the 13 `FaceMoveType` values. -/
instance instFintype : Fintype FaceMoveType := Fintype.ofEquiv (Option (Face × Bool))
  { toFun := fun | none => .id | some ⟨f, d⟩ => .turn f d
    invFun := fun | .id => none | .turn f d => some ⟨f, d⟩
    left_inv := fun | none => rfl | some _ => rfl
    right_inv := fun | .id => rfl | .turn _ _ => rfl }
@[simp] theorem card : Fintype.card FaceMoveType = 13 := by decide
/-- Realizes a `FaceMoveType` as a 0- or 1-twist finite sequence on `Cell p k L`. -/
def toList {p : Parity} {k : CubeKind} {L : Type u} : FaceMoveType → FinTwistSeq p k L
  | .id => [] | .turn f dir => [⟨f.axis, f.sign.toExtCoord, if dir then .one else .three⟩]
@[simp] theorem toList_id {p : Parity} {k : CubeKind} {L : Type u} :
    (FaceMoveType.id.toList : FinTwistSeq p k L) = [] := by rfl
@[simp] theorem toList_turn {p : Parity} {k : CubeKind} {L : Type u} (f : Face) (dir : Bool) :
    ((FaceMoveType.turn f dir).toList : FinTwistSeq p k L) =
      [⟨f.axis, f.sign.toExtCoord, if dir then .one else .three⟩] := by rfl
theorem length_toList_le_one {p : Parity} {k : CubeKind} {L : Type u} (fc : FaceMoveType) :
    (fc.toList (p := p) (k := k) (L := L)).length ≤ 1 := by cases fc <;> simp
/-- Conjugation of a `FaceMoveType` by `g : OctaRot`. -/
def conj (g : OctaRot) : FaceMoveType → FaceMoveType
  | .id => .id
  | .turn f dir =>
    .turn (g.actFace f) (match g.flip (g.perm f.axis) with | .pos => dir | .neg => !dir)
end FaceMoveType

/-- The 13 types of slice moves $S_{a,\alpha}$ (`arXiv:2502.01650v1`, line 527). -/
inductive SliceMoveType : Type
  | id : SliceMoveType | turn (axis : Axis) (sign : Sign) (dir : Bool) : SliceMoveType
  deriving DecidableEq, Repr

namespace SliceMoveType
/-- Finite enumeration of the 13 `SliceMoveType` values. -/
instance instFintype : Fintype SliceMoveType := Fintype.ofEquiv (Option (Axis × Sign × Bool))
  { toFun := fun | none => .id | some ⟨ax, s, d⟩ => .turn ax s d
    invFun := fun | .id => none | .turn ax s d => some ⟨ax, s, d⟩
    left_inv := fun | none => rfl | some _ => rfl
    right_inv := fun | .id => rfl | .turn _ _ _ => rfl }
@[simp] theorem card : Fintype.card SliceMoveType = 13 := by decide
/-- Realizes a `SliceMoveType` at layer index `x` as a 0- or 1-twist finite sequence. -/
def toList {p : Parity} {k : CubeKind} {L : Type u} (x : Layer p L) :
    SliceMoveType → FinTwistSeq p k L
  | .id => [] | .turn ax s dir => [⟨ax, .inner (s.actNeg x), if dir then .one else .three⟩]
@[simp] theorem toList_id {p : Parity} {k : CubeKind} {L : Type u} (x : Layer p L) :
    (SliceMoveType.id.toList x : FinTwistSeq p k L) = [] := by rfl
@[simp] theorem toList_turn {p : Parity} {k : CubeKind} {L : Type u} (x : Layer p L)
    (ax : Axis) (s : Sign) (dir : Bool) : ((SliceMoveType.turn ax s dir).toList x :
      FinTwistSeq p k L) = [⟨ax, .inner (s.actNeg x), if dir then .one else .three⟩] := by rfl
theorem length_toList_le_one {p : Parity} {k : CubeKind} {L : Type u} (a : SliceMoveType)
    (x : Layer p L) : (a.toList (k := k) x).length ≤ 1 := by cases a <;> simp
theorem isParallel_of_mem_toList {p : Parity} {k : CubeKind} {L : Type u} {a : SliceMoveType}
    {x₁ x₂ : Layer p L} {t₁ t₂ : BasicTwist p k L} (h₁ : t₁ ∈ a.toList x₁)
    (h₂ : t₂ ∈ a.toList x₂) : t₁.IsParallel t₂ := by
  cases a with | id => simp at h₁ | turn ax s dir =>
    simp only [toList_turn, List.mem_singleton] at h₁ h₂; subst h₁; subst h₂
    rw [BasicTwist.isParallel_def]
theorem commute_finSeqPerm {p : Parity} {k : CubeKind} {L : Type u} (a : SliceMoveType)
    (x₁ x₂ : Layer p L) :
    Commute (finSeqPerm (a.toList (k := k) x₁)) (finSeqPerm (a.toList (k := k) x₂)) := by
  cases a with | id => simp [Commute] | turn ax s dir =>
    simp only [toList_turn, finSeqPerm_cons, finSeqPerm_nil, one_mul]
    exact BasicTwist.commute_toPerm_of_isParallel (by rw [BasicTwist.isParallel_def])
/-- Conjugation of a `SliceMoveType` by `g : OctaRot`. -/
def conj (g : OctaRot) : SliceMoveType → SliceMoveType
  | .id => .id
  | .turn ax s dir => .turn (g.perm ax) ((g.flip (g.perm ax)).mul s)
      (match g.flip (g.perm ax) with | .pos => dir | .neg => !dir)
end SliceMoveType

/-- One `(S_{a,x}, S_{b,y}, F_c)` triple in a cluster move sequence. -/
abbrev ClusterMoveStep : Type := SliceMoveType × SliceMoveType × FaceMoveType
/-- Finite template `[(a₁, b₁, c₁), …, (aₖ, bₖ, cₖ)]` specifying a cluster move sequence. -/
abbrev ClusterMoveTemplate : Type := List ClusterMoveStep

namespace ClusterMoveTemplate
/-- Instantiates `T` at `(x, y)` into the twist list `⟨S_{a₁,x}, S_{b₁,y}, F_{c₁}, …⟩`. -/
def instantiate {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (x y : Layer p L) : FinTwistSeq p k L :=
  T.flatMap fun ⟨a, b, fc⟩ => a.toList x ++ b.toList y ++ fc.toList
/-- Subsequence `⟨S_{a₁,x}, F_{c₁}, …, S_{aₖ,x}, F_{cₖ}⟩` for Property (III.1). -/
def instantiateXFace {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (x : Layer p L) : FinTwistSeq p k L := T.flatMap fun ⟨a, _, fc⟩ => a.toList x ++ fc.toList
/-- Subsequence `⟨S_{b₁,y}, F_{c₁}, …, S_{bₖ,y}, F_{cₖ}⟩` for Property (III.2). -/
def instantiateYFace {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (y : Layer p L) : FinTwistSeq p k L := T.flatMap fun ⟨_, b, fc⟩ => b.toList y ++ fc.toList
/-- Subsequence `⟨F_{c₁}, …, F_{cₖ}⟩` of face moves only for Property (III.3). -/
def instantiateFaceOnly {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate) :
    FinTwistSeq p k L := T.flatMap fun ⟨_, _, fc⟩ => fc.toList
theorem instantiate_def {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (x y : Layer p L) : (T.instantiate x y : FinTwistSeq p k L) =
      T.flatMap fun s : ClusterMoveStep => s.1.toList x ++ s.2.1.toList y ++ s.2.2.toList := by
  rfl
theorem instantiateXFace_def {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (x : Layer p L) : (T.instantiateXFace x : FinTwistSeq p k L) =
      T.flatMap fun s : ClusterMoveStep => s.1.toList x ++ s.2.2.toList := by rfl
theorem instantiateYFace_def {p : Parity} {k : CubeKind} {L : Type u} (T : ClusterMoveTemplate)
    (y : Layer p L) : (T.instantiateYFace y : FinTwistSeq p k L) =
      T.flatMap fun s : ClusterMoveStep => s.2.1.toList y ++ s.2.2.toList := by rfl
theorem instantiateFaceOnly_def {p : Parity} {k : CubeKind} {L : Type u}
    (T : ClusterMoveTemplate) : (T.instantiateFaceOnly : FinTwistSeq p k L) =
      T.flatMap fun s : ClusterMoveStep => s.2.2.toList := by rfl
@[simp] theorem instantiate_append {p : Parity} {k : CubeKind} {L : Type u}
    (T₁ T₂ : ClusterMoveTemplate) (x y : Layer p L) : ((T₁ ++ T₂).instantiate x y :
      FinTwistSeq p k L) = T₁.instantiate x y ++ T₂.instantiate x y := List.flatMap_append
/-- Conjugates every step of a `ClusterMoveTemplate` by `g : OctaRot`. -/
def conj (g : OctaRot) (T : ClusterMoveTemplate) : ClusterMoveTemplate :=
  T.map fun ⟨a, b, fc⟩ => (a.conj g, b.conj g, fc.conj g)
@[simp] theorem length_conj (g : OctaRot) (T : ClusterMoveTemplate) :
    (T.conj g).length = T.length := List.length_map _
theorem slice_of_mem_instantiate {p : Parity} {k : CubeKind} {L : Type u}
    {T : ClusterMoveTemplate} {x y : Layer p L} {t : BasicTwist p k L}
    (ht : t ∈ T.instantiate x y) : t.slice.IsExtreme ∨ t.slice = .inner x ∨
      t.slice = .inner (-x) ∨ t.slice = .inner y ∨ t.slice = .inner (-y) := by
  have hsl : ∀ (a : SliceMoveType) (z : Layer p L), t ∈ a.toList z →
      t.slice = .inner z ∨ t.slice = .inner (-z) := fun a z h => by
    cases a with | id => simp at h | turn ax s dir =>
      simp only [SliceMoveType.toList_turn, List.mem_singleton] at h; subst h; cases s <;> simp
  unfold instantiate at ht; rw [List.mem_flatMap] at ht
  rcases ht with ⟨⟨a, b, fc⟩, _, hmem⟩; rw [List.mem_append, List.mem_append] at hmem
  rcases hmem with (ha | hb) | hfc
  · exact (hsl a x ha).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr (Or.inr (hsl b y hb)))
  · cases fc with | id => simp at hfc | turn f dir =>
      simp only [FaceMoveType.toList_turn, List.mem_singleton] at hfc; subst hfc
      exact Or.inl (ExtCoord.isExtreme_toExtCoord f.sign)
end ClusterMoveTemplate

/-- Predicate characterizing when `T : ClusterMoveTemplate` is a **cluster move solution** for
cluster pattern `h` at parity `p`, encoding Properties (I)–(III) (`arXiv:2502.01650v1`,
lines 534–543). -/
structure IsClusterMoveSolution {p : Parity} (h : ClusterPattern) (T : ClusterMoveTemplate) :
    Prop where
  solves : ∀ {L : Type u} (x y : Layer p L) (c : Cell p .edgeless L) (f : Config p .edgeless L),
    c.InFrontUpperRight → c.coord .x = .inner x → c.coord .y = .inner y →
    (∀ g : OctaRot, f (g • c) = some (h g)) →
    ∀ d ∈ clusterSet c, (BasicSeq.ofList (T.instantiate x y)).act f d = fSolved d
  fixes_swap : ∀ {L : Type u} (x y : Layer p L) (c' : Cell p .edgeless L),
    x.IsPos → y.IsNonneg → x ≠ y → ¬ y.IsZero → c'.InFrontUpperRight →
    c'.coord .x = .inner y → c'.coord .y = .inner x →
    ∀ d ∈ clusterSet c', finSeqPerm (T.instantiate x y) d = d
  subseq_id : ∀ {L : Type u} (x y : Layer p L),
    (finSeqPerm (T.instantiateXFace x) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm (T.instantiateYFace y) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm T.instantiateFaceOnly : Equiv.Perm (Cell p .edgeless L)) = 1

/-! ### 4. Schütze's 3-Cycle, 24 Conjugates, $A_{24}$ Generation, and Lemma 14 -/

private theorem commutator_apply_eq_self {α : Type*} (σ τ : Equiv.Perm α) (I : Set α)
    (hI : ∀ w, σ w ≠ w → τ w ≠ w → w ∈ I) {z : α} (hz : z ∉ I) (hσz : σ z ∉ I) (hτz : τ z ∉ I) :
    (τ⁻¹ * σ⁻¹ * τ * σ) z = z := by
  change τ⁻¹ (σ⁻¹ (τ (σ z))) = z; by_cases hσ : σ z = z
  · by_cases hτ : τ z = z
    · rw [hσ, hτ, perm_inv_eq hσ, perm_inv_eq hτ]
    · rw [hσ, perm_inv_eq (by_contra fun h => hτz (hI (τ z) h fun h2 => hτ (τ.injective h2))),
        perm_inv_apply]
  · rw [by_contra fun h => hσz (hI (σ z) (fun h2 => hσ (σ.injective h2)) h), perm_inv_apply,
      perm_inv_eq (by_contra fun h => hz (hI z hσ h))]

private theorem commutator_three_cycle_of_unique_inter {α : Type*} {π ρ : Equiv.Perm α} {u : α}
    (hπu : π u ≠ u) (hρu : ρ u ≠ u) (huniq : ∀ w, π w ≠ w → ρ w ≠ w → w = u) :
    (ρ⁻¹ * π⁻¹ * ρ * π) (π⁻¹ u) = u ∧ (ρ⁻¹ * π⁻¹ * ρ * π) u = ρ⁻¹ u ∧
    (ρ⁻¹ * π⁻¹ * ρ * π) (ρ⁻¹ u) = π⁻¹ u ∧
    (∀ z, z ≠ π⁻¹ u → z ≠ u → z ≠ ρ⁻¹ u → (ρ⁻¹ * π⁻¹ * ρ * π) z = z) := by
  have hρ_πu := by_contra fun h => hπu (huniq (π u) (fun h2 => hπu (π.injective h2)) h)
  have hπ_ρu := by_contra fun h => hρu (huniq (ρ u) h (fun h2 => hρu (ρ.injective h2)))
  have hπinv_ne : π⁻¹ u ≠ u := fun h =>
    hπu ((perm_apply_inv π u).symm.trans (congrArg (⇑π) h)).symm
  have hρ_πinv := by_contra fun h =>
    hπinv_ne (huniq (π⁻¹ u) (by rw [perm_apply_inv]; exact hπinv_ne.symm) h)
  have hρinv_ne : ρ⁻¹ u ≠ u := fun h =>
    hρu ((perm_apply_inv ρ u).symm.trans (congrArg (⇑ρ) h)).symm
  have hπ_ρinv := by_contra fun h =>
    hρinv_ne (huniq (ρ⁻¹ u) h (by rw [perm_apply_inv]; exact hρinv_ne.symm))
  refine ⟨by change ρ⁻¹ (π⁻¹ (ρ (π (π⁻¹ u)))) = u
             rw [perm_apply_inv, perm_inv_eq hπ_ρu, perm_inv_apply],
    by change ρ⁻¹ (π⁻¹ (ρ (π u))) = ρ⁻¹ u; rw [hρ_πu, perm_inv_apply],
    by change ρ⁻¹ (π⁻¹ (ρ (π (ρ⁻¹ u)))) = π⁻¹ u
       rw [hπ_ρinv, perm_apply_inv, perm_inv_eq hρ_πinv],
    fun z hz1 hz2 hz3 => commutator_apply_eq_self π ρ {u} (fun w hw1 hw2 => huniq w hw1 hw2)
      hz2 (fun h => hz1 (perm_inv_eq h).symm) (fun h => hz3 (perm_inv_eq h).symm)⟩

/-- Schütze's 10-move 3-cycle (`eq:3-cycle-seq`, `arXiv:2502.01650v1`, line 423) encoded as a
5-step `ClusterMoveTemplate`. -/
def schutzeTemplate : ClusterMoveTemplate :=
  [(.id, .turn .x .pos false, .id), (.turn .z .pos true, .turn .x .pos true, .id),
   (.turn .z .pos false, .id, .turn Face.up true), (.turn .z .pos true, .turn .x .pos false, .id),
   (.turn .z .pos false, .turn .x .pos true, .turn Face.up false)]

private def baseG1 : OctaRot := (axisOctaRot .z)⁻¹
private def baseG2 : OctaRot := (axisOctaRot .x)⁻¹ * baseG1
private def baseG3 : OctaRot := (axisOctaRot .y)⁻¹ * baseG2
private theorem toPerm_one {p : Parity} {k : CubeKind} {L : Type u} (i : Axis) (α : ExtCoord p L) :
    (⟨i, α, .one⟩ : BasicTwist p k L).toPerm = quarterTurn i α := by simp [BasicTwist.toPerm_def]
private theorem toPerm_three {p : Parity} {k : CubeKind} {L : Type u} (i : Axis)
    (α : ExtCoord p L) : (⟨i, α, .three⟩ : BasicTwist p k L).toPerm = (quarterTurn i α)⁻¹ := by
  rw [BasicTwist.toPerm_def, TwistPower.toNat_three, ← quarterTurn_inv_eq_pow_three]

private theorem schutzeTemplate_prop3 {p : Parity} {L : Type u} (x y : Layer p L) :
    (finSeqPerm (schutzeTemplate.instantiateXFace x) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm (schutzeTemplate.instantiateYFace y) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm schutzeTemplate.instantiateFaceOnly : Equiv.Perm (Cell p .edgeless L)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [schutzeTemplate, ClusterMoveTemplate.instantiateXFace,
      ClusterMoveTemplate.instantiateYFace, ClusterMoveTemplate.instantiateFaceOnly,
      List.flatMap_cons, List.flatMap_nil, SliceMoveType.toList_id, SliceMoveType.toList_turn,
      FaceMoveType.toList_id, FaceMoveType.toList_turn, Sign.actNeg_pos, Face.up_axis,
      Face.up_sign, Sign.toExtCoord_pos_val, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      List.cons_append, finSeqPerm_cons, finSeqPerm_nil, one_mul, toPerm_one, toPerm_three] <;>
    group

private theorem schutzeTemplate_effect {p : Parity} {L : Type u} {x y : Layer p L}
    (hx : x.IsPos) (hy : y.IsNonneg) :
    let c : Cell p .edgeless L := Cell.mkFront x y
    let C := finSeqPerm (schutzeTemplate.instantiate (k := .edgeless) x y)
    C (baseG1 • c) = baseG2 • c ∧ C (baseG2 • c) = baseG3 • c ∧ C (baseG3 • c) = baseG1 • c ∧
    (∀ d : Cell p .edgeless L, d ≠ baseG1 • c → d ≠ baseG2 • c → d ≠ baseG3 • c → C d = d) := by
  intro c C
  let r : Equiv.Perm (Cell p .edgeless L) := quarterTurn .x (.inner y)
  let f : Equiv.Perm (Cell p .edgeless L) := quarterTurn .z (.inner x)
  let ρ : Equiv.Perm (Cell p .edgeless L) := quarterTurn .y .posInf
  let π : Equiv.Perm (Cell p .edgeless L) := f⁻¹ * (r⁻¹)⁻¹ * f * r⁻¹
  have hC : C = ρ⁻¹ * π⁻¹ * ρ * π := by
    dsimp only [C, r, f, ρ, π]
    simp only [schutzeTemplate, ClusterMoveTemplate.instantiate, List.flatMap_cons,
      List.flatMap_nil, SliceMoveType.toList_id, SliceMoveType.toList_turn, FaceMoveType.toList_id,
      FaceMoveType.toList_turn, Sign.actNeg_pos, Face.up_axis, Face.up_sign,
      Sign.toExtCoord_pos_val, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      finSeqPerm_cons, finSeqPerm_nil, one_mul, toPerm_one, toPerm_three]; group
  let u : Cell p .edgeless L := Cell.ofFacePlane Face.up x y
  have hu_x : u.coord .x = .inner y := by
    simpa using Cell.ofFacePlane_coord_prev (k := .edgeless) Face.up x y
  have hu_y : u.coord .y = .posInf := by
    simpa using Cell.ofFacePlane_coord_axis (k := .edgeless) Face.up x y
  have hu_z : u.coord .z = .inner x := by
    simpa using Cell.ofFacePlane_coord_next (k := .edgeless) Face.up x y
  have hg1 : baseG1 • c = r u := by
    change (axisOctaRot .z)⁻¹ • c = r u
    suffices axisOctaRot .z • r u = c by rw [← this, inv_smul_smul]
    apply Cell.ext_coord_edgeless; ext i
    rw [axisOctaRot_smul_cell, quarterTurn_apply_of_eq .x (.inner y) hu_x]
    cases i <;> simp [c, hu_x, hu_y, hu_z]
  have hg2 : baseG2 • c = u := by
    change ((axisOctaRot .x)⁻¹ * baseG1) • c = u
    rw [mul_smul, hg1, quarterTurn_apply_of_eq .x (.inner y) hu_x, ← axisOctaRot_smul_cell,
      inv_smul_smul]
  have hg3 : baseG3 • c = ρ⁻¹ u := by
    change ((axisOctaRot .y)⁻¹ * baseG2) • c = ρ⁻¹ u; rw [mul_smul, hg2]; symm; apply perm_inv_eq
    have hy' : ((axisOctaRot .y)⁻¹ • u).coord .y = .posInf := by
      have h1 := rotCell_coord_self .y ((axisOctaRot .y)⁻¹ • u)
      rwa [← axisOctaRot_smul_cell, smul_inv_smul, hu_y] at h1
    rw [quarterTurn_apply_of_eq .y .posInf hy', ← axisOctaRot_smul_cell, smul_inv_smul]
  have hπinv_u : π⁻¹ u = r u := perm_inv_eq <| by
    have hfu_x : (f u).coord .x ≠ .inner y := by
      rw [quarterTurn_apply_of_eq .z (.inner x) hu_z, rotCell_coord, rotCoord_z_x, hu_y]; simp
    change f⁻¹ ((r⁻¹)⁻¹ (f (r⁻¹ (r u)))) = u
    rw [inv_inv, perm_inv_apply r u, quarterTurn_apply_of_ne .x (.inner y) hfu_x, perm_inv_apply]
  have hπu : π u ≠ u := fun h => by
    have hf := congrArg Cell.face (show r u = u by rw [← hπinv_u, perm_inv_eq h])
    rw [quarterTurn_apply_of_eq .x (.inner y) hu_x, rotCell_face] at hf
    dsimp only [u] at hf; rw [Cell.ofFacePlane_face] at hf; exact absurd hf (by decide)
  have hρu : ρ u ≠ u := fun h => by
    have hz1 := congrArg (fun d => d.coord .z) h
    rw [quarterTurn_apply_of_eq .y .posInf hu_y, rotCell_coord, rotCoord_y_z, hu_x, hu_z] at hz1
    simp only [ExtCoord.neg_inner, ExtCoord.inner.injEq] at hz1
    have hgx := (Layer.isPos_def x).mp hx; have hgy := (Layer.isNonneg_def y).mp hy
    have hgn := congrArg Layer.grade hz1; rw [Layer.grade_neg] at hgn; omega
  let I₁ : Set (Cell p .edgeless L) :=
    {w | w.face.axis = .y ∧ w.coord .x = .inner y ∧ w.coord .z = .inner x}
  have hI₁ : ∀ w, r⁻¹ w ≠ w → f w ≠ w → w ∈ I₁ := fun w hrw hfw => by
    have hwx := by_contra fun hne => hrw (perm_inv_eq (quarterTurn_apply_of_ne .x (.inner y) hne))
    have hwz := by_contra fun hne => hfw (quarterTurn_apply_of_ne .z (.inner x) hne)
    have hnx : w.face.axis ≠ .x := fun h =>
      (w.coord_edgeless_isInner_iff .x).mp (by simp [hwx]) h.symm
    have hnz : w.face.axis ≠ .z := fun h =>
      (w.coord_edgeless_isInner_iff .z).mp (by simp [hwz]) h.symm
    exact ⟨by rcases hax : w.face.axis <;> simp_all, hwx, hwz⟩
  have huniq : ∀ w, π w ≠ w → ρ w ≠ w → w = u := fun w hπw hρw => by
    have hwy := by_contra fun hne => hρw (quarterTurn_apply_of_ne .y .posInf hne)
    have hwax : w.face.axis = .y := ((w.coord_edgeless_isExtreme_iff .y).mp (by simp [hwy])).symm
    have hwface : w.face = Face.up := Face.ext hwax
      (Sign.toExtCoord_injective (p := p) (L := L) (by rw [← w.coord_face, hwax, hwy]; rfl))
    have hrfx : ∀ fc : Face, rotFace .x fc = Face.up → fc.axis ≠ .y := by decide
    have hrfz : ∀ fc : Face, fc = Face.up → (rotFace .z fc).axis ≠ .y := by decide
    have hwI₁ : w ∈ I₁ := by_contra fun hnotI => hπw <|
      commutator_apply_eq_self r⁻¹ f I₁ hI₁ hnotI
        (fun hrI => hrfx (r⁻¹ w).face (by
          have hw_eq := (perm_apply_inv r w).symm
          rw [quarterTurn_apply_of_eq .x (.inner y) hrI.2.1] at hw_eq
          have hf := congrArg Cell.face hw_eq; rw [hwface, rotCell_face] at hf; exact hf.symm)
          hrI.1)
        (fun hfI => by
          by_cases hwz : w.coord .z = .inner x
          · have hff : (f w).face = rotFace .z w.face := by
              rw [quarterTurn_apply_of_eq .z (.inner x) hwz, rotCell_face]
            exact hrfz w.face hwface (hff ▸ hfI.1)
          · rw [quarterTurn_apply_of_ne .z (.inner x) hwz] at hfI; exact hnotI hfI)
    apply Cell.ext_coord_edgeless; ext i
    cases i with | x => rw [hwI₁.2.1, hu_x] | y => rw [hwy, hu_y] | z => rw [hwI₁.2.2, hu_z]
  have hcomm := commutator_three_cycle_of_unique_inter hπu hρu huniq
  rw [hπinv_u, ← hg1, ← hg3, ← hg2] at hcomm; change C _ = _ ∧ C _ = _ ∧ C _ = _ ∧ _; rwa [hC]

private def octaPerm {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot) :
    Equiv.Perm (Cell p k L) := MulAction.toPerm g
private def conjTwist {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (t : BasicTwist p k L) : BasicTwist p k L :=
  ⟨g.perm t.axis, (g.flip (g.perm t.axis)).actNeg t.slice,
    match g.flip (g.perm t.axis) with | .pos => t.power | .neg => t.power.inv⟩
private theorem conj_axisOctaRot : ∀ (g : OctaRot) (i : Axis), g * axisOctaRot i * g⁻¹ =
    match g.flip (g.perm i) with
    | .pos => axisOctaRot (g.perm i) | .neg => (axisOctaRot (g.perm i))⁻¹ := by decide

private theorem toPerm_conjTwist {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (t : BasicTwist p k L) : (conjTwist g t).toPerm = octaPerm g * t.toPerm * (octaPerm g)⁻¹ := by
  have hqt : ∀ (i : Axis) (α : ExtCoord p L),
      octaPerm (k := k) g * quarterTurn i α * (octaPerm g)⁻¹ = match g.flip (g.perm i) with
        | .pos => quarterTurn (g.perm i) ((g.flip (g.perm i)).actNeg α)
        | .neg => (quarterTurn (g.perm i) ((g.flip (g.perm i)).actNeg α))⁻¹ := fun i α => by
    ext d : 1; let j := g.perm i; let s := g.flip j
    have hcoord : (g⁻¹ • d).coord i = α ↔ d.coord j = s.actNeg α := by
      rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, OctaRot.inv_flip, OctaRot.inv_perm,
        inv_inv]; change s.actNeg (d.coord j) = α ↔ d.coord j = s.actNeg α
      exact ⟨fun h => by rw [← h, ← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos],
        fun h => by rw [h, ← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos]⟩
    change g • quarterTurn i α (g⁻¹ • d) = _; by_cases hc : d.coord j = s.actNeg α
    · rw [quarterTurn_apply_of_eq i α (hcoord.mpr hc), ← axisOctaRot_smul_cell, smul_smul,
        smul_smul, conj_axisOctaRot g i]
      cases hs : g.flip (g.perm i) with
      | pos =>
        rw [axisOctaRot_smul_cell, quarterTurn_apply_of_eq _ _ (by simpa [s, j, hs] using hc)]
      | neg =>
        symm; apply perm_inv_eq
        have hc2 : ((axisOctaRot (g.perm i))⁻¹ • d).coord (g.perm i) = Sign.neg.actNeg α := by
          have h1 := rotCell_coord_self (g.perm i) ((axisOctaRot (g.perm i))⁻¹ • d)
          rw [← axisOctaRot_smul_cell, smul_inv_smul] at h1; rw [← h1]; simpa [s, j, hs] using hc
        rw [quarterTurn_apply_of_eq _ _ hc2, ← axisOctaRot_smul_cell, smul_inv_smul]
    · rw [quarterTurn_apply_of_ne i α (mt hcoord.mp hc), smul_inv_smul]
      cases hs : g.flip (g.perm i) with
      | pos => rw [quarterTurn_apply_of_ne _ _ (by simpa [s, j, hs] using hc)]
      | neg =>
        exact (perm_inv_eq (quarterTurn_apply_of_ne _ _ (by simpa [s, j, hs] using hc))).symm
  have hconj_pow : ∀ (σ : Equiv.Perm (Cell p k L)) (n : ℕ),
      octaPerm g * σ ^ n * (octaPerm g)⁻¹ = (octaPerm g * σ * (octaPerm g)⁻¹) ^ n := fun σ n => by
    induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
  rw [BasicTwist.toPerm_def, BasicTwist.toPerm_def, hconj_pow, hqt]; dsimp only [conjTwist]
  generalize g.flip (g.perm t.axis) = sg; cases sg with
  | pos => rfl
  | neg =>
    let q : Equiv.Perm (Cell p k L) := quarterTurn (g.perm t.axis) (Sign.neg.actNeg t.slice)
    have hq4 : q ^ 4 = 1 := quarterTurn_pow_four _ _
    change q ^ t.power.inv.toNat = (q⁻¹) ^ t.power.toNat
    cases t.power <;> simp only [TwistPower.inv_one, TwistPower.inv_two, TwistPower.inv_three,
      TwistPower.toNat_one, TwistPower.toNat_two, TwistPower.toNat_three] <;>
      (rw [← mul_one ((q⁻¹) ^ _), ← hq4]; group)

private theorem finSeqPerm_map_conjTwist {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (l : FinTwistSeq p k L) :
    finSeqPerm (l.map (conjTwist g)) = octaPerm g * finSeqPerm l * (octaPerm g)⁻¹ := by
  induction l with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, finSeqPerm_cons, toPerm_conjTwist, ih]; group
private theorem face_toList_conj {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (fc : FaceMoveType) :
    (fc.conj g).toList = (fc.toList : FinTwistSeq p k L).map (conjTwist g) := by
  cases fc with | id => rfl | turn f dir =>
    cases hs : g.flip (g.perm f.axis) <;> cases dir <;> simp [FaceMoveType.conj, conjTwist, hs]
private theorem slice_toList_conj {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (a : SliceMoveType) (x : Layer p L) :
    (a.conj g).toList x = (a.toList x : FinTwistSeq p k L).map (conjTwist g) := by
  cases a with | id => rfl | turn ax sg dir =>
    cases hs : g.flip (g.perm ax) <;> cases sg <;> cases dir <;>
      simp [SliceMoveType.conj, conjTwist, hs]
private theorem finSeqPerm_conj_instantiate {p : Parity} {k : CubeKind} {L : Type u} (g : OctaRot)
    (T : ClusterMoveTemplate) (x y : Layer p L) :
    (finSeqPerm ((T.conj g).instantiate x y) : Equiv.Perm (Cell p k L)) =
      octaPerm g * finSeqPerm (T.instantiate x y) * (octaPerm g)⁻¹ := by
  suffices ((T.conj g).instantiate x y : FinTwistSeq p k L) =
      (T.instantiate x y).map (conjTwist g) by rw [this, finSeqPerm_map_conjTwist]
  unfold ClusterMoveTemplate.conj ClusterMoveTemplate.instantiate
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext ⟨a, b, fc⟩; simp [slice_toList_conj, face_toList_conj]

private def octaToFin (g : OctaRot) : Fin 24 :=
  let p : Fin 6 := match g.perm .x, g.perm .y with
    | .x, .y => 0 | .y, .z => 1 | .z, .x => 2
    | .x, .z => 3 | .z, .y => 4 | .y, .x => 5 | _, _ => 0
  let fx : Fin 4 := match g.flip .x, g.flip .y with
    | .pos, .pos => 0 | .pos, .neg => 1 | .neg, .pos => 2 | .neg, .neg => 3
  ⟨4 * p.1 + fx.1, by omega⟩
private def octaAxisWords : Array (List Axis) :=
  #[ [], [.x, .x], [.y, .y], [.z, .z], [.x, .y], [.x, .x, .x, .y], [.x, .y, .x, .x],
     [.x, .y, .y, .y], [.x, .x, .y, .x], [.y, .x], [.z, .y], [.x, .z], [.x, .x, .x], [.x],
     [.x, .y, .y], [.x, .z, .z], [.y], [.x, .x, .y], [.y, .y, .y], [.y, .x, .x], [.x, .y, .x],
     [.z, .z, .z], [.z], [.x, .x, .z] ]
private def octaGen (i : Fin 24) : OctaRot := ((octaAxisWords.getD i.1 []).map axisOctaRot).prod
private theorem octaToFin_octaGen : ∀ i : Fin 24, octaToFin (octaGen i) = i := by decide
private theorem octaGen_octaToFin : ∀ g : OctaRot, octaGen (octaToFin g) = g := by decide
private def octaEquiv : OctaRot ≃ Fin 24 :=
  ⟨octaToFin, octaGen, octaGen_octaToFin, octaToFin_octaGen⟩

private def genTriples : Array (Fin 24 × Fin 24 × Fin 24) :=
  #[ (21, 8, 14), (20, 9, 15), (23, 10, 12), (22, 11, 13), (16, 0, 21), (17, 1, 20),
     (18, 2, 23), (19, 3, 22), (14, 4, 16), (15, 5, 17), (12, 6, 18), (13, 7, 19),
     (8, 20, 2), (9, 21, 3), (10, 22, 0), (11, 23, 1), (5, 12, 8), (4, 13, 9),
     (7, 14, 10), (6, 15, 11), (2, 16, 5), (3, 17, 4), (0, 18, 7), (1, 19, 6) ]
private def stepFin (i x : Fin 24) : Fin 24 :=
  let (a, b, c) := genTriples.getD i.1 (0, 0, 0)
  if x = a then b else if x = b then c else if x = c then a else x
private def stepOcta (g₀ g : OctaRot) : OctaRot :=
  if g = g₀ * baseG1 then g₀ * baseG2 else if g = g₀ * baseG2 then g₀ * baseG3
  else if g = g₀ * baseG3 then g₀ * baseG1 else g
private theorem octaGen_stepFin : ∀ (i : Fin 24) (g : OctaRot),
    octaGen (stepFin i (octaToFin g)) = stepOcta (octaGen i) g := by decide
private def actFinWord : List (Fin 24) → Fin 24 → Fin 24
  | [], x => x | i :: is, x => actFinWord is (stepFin i x)
private theorem actFinWord_append (w₁ w₂ : List (Fin 24)) (x : Fin 24) :
    actFinWord (w₁ ++ w₂) x = actFinWord w₂ (actFinWord w₁ x) := by
  induction w₁ generalizing x with | nil => rfl | cons _ _ ih => exact ih _

private def cycleArr : Array (List (Fin 24)) :=
  #[ [14, 14, 14, 14, 18, 18, 0, 18, 14, 14], [15, 15, 2, 2, 2, 2, 18, 18, 0, 18, 2, 2, 15],
     [20, 20, 20, 20, 8, 8, 8, 8, 0, 8, 8, 20, 20], [21, 21, 8, 8, 0, 8, 21], [8, 8, 0, 8],
     [20, 20, 8, 8, 8, 8, 0, 8, 8, 20], [10, 10, 2, 2, 18, 18, 0, 18, 2, 10],
     [18, 18, 18, 18, 0, 18, 18], [], [17, 17, 17, 17, 8, 8, 0, 8, 17, 17], [18, 18, 0, 18],
     [3, 3, 14, 14, 18, 18, 0, 18, 14, 3], [2, 2, 18, 18, 0, 18, 2], [17, 17, 8, 8, 0, 8, 17],
     [0], [19, 19, 10, 10, 2, 2, 18, 18, 0, 18, 2, 10, 19], [8, 8, 8, 8, 0, 8, 8],
     [21, 21, 21, 21, 8, 8, 0, 8, 21, 21], [6, 6, 2, 2, 2, 2, 18, 18, 0, 18, 2, 2, 6],
     [7, 7, 14, 14, 18, 18, 0, 18, 14, 7], [0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0], [],
     [14, 14, 18, 18, 0, 18, 14], [2, 2, 2, 2, 18, 18, 0, 18, 2, 2] ]
private def c3Fin (u x : Fin 24) : Fin 24 :=
  if x = 21 then 8 else if x = 8 then u else if x = u then 21 else x
private def finCyclePerm (u : Fin 24) : Equiv.Perm (Fin 24) :=
  Equiv.swap (21 : Fin 24) u * Equiv.swap 21 8
private theorem finCyclePerm_eq_c3Fin : ∀ (u x : Fin 24), u ≠ 21 → u ≠ 8 →
    finCyclePerm u x = c3Fin u x := by decide
private theorem exists_fin_cycle {u : Fin 24} (hu1 : u ≠ 21) (hu2 : u ≠ 8) :
    finCyclePerm u ∈ alternatingGroup (Fin 24) ∧
    ∃ w : List (Fin 24), w.length ≤ 13 ∧ ∀ x : Fin 24, actFinWord w x = finCyclePerm u x := by
  have hraw : ∀ v : Fin 24, v ≠ 21 → v ≠ 8 → (cycleArr.getD v.1 []).length ≤ 13 ∧
      ∀ x : Fin 24, actFinWord (cycleArr.getD v.1 []) x = c3Fin v x := by decide
  obtain ⟨hlen, hw⟩ := hraw u hu1 hu2
  exact ⟨Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨21, u, hu1.symm, rfl⟩
    ⟨21, 8, by decide, rfl⟩, cycleArr.getD u.1 [], hlen,
    fun x => (hw x).trans (finCyclePerm_eq_c3Fin u x hu1 hu2).symm⟩

private theorem exists_fin_step {z y : Fin 24} (hz1 : z ≠ 21) (hz2 : z ≠ 8) :
    ∃ (φ : Equiv.Perm (Fin 24)) (ws : List (Fin 24)), φ ∈ alternatingGroup (Fin 24) ∧
      ws.length ≤ 39 ∧ (∀ x, actFinWord ws x = φ x) ∧ φ z = y ∧
      (∀ x : Fin 24, x ≠ 21 → x ≠ 8 → x ≠ z → x ≠ y → φ x = x) := by
  have h21_8 : (21 : Fin 24) ≠ 8 := by decide
  obtain ⟨hz_alt, wz, hwz_len, hwz⟩ := exists_fin_cycle hz1 hz2
  have hcz := fun x => finCyclePerm_eq_c3Fin z x hz1 hz2
  by_cases hy1 : y = 21
  · exact ⟨finCyclePerm z, wz, hz_alt, by omega, hwz, by simp [hcz, c3Fin, hz1, hz2, hy1],
      fun x hx1 hx2 hxz _ => by simp [hcz, c3Fin, hx1, hx2, hxz]⟩
  · by_cases hy2 : y = 8
    · refine ⟨finCyclePerm z * finCyclePerm z, wz ++ wz, Subgroup.mul_mem _ hz_alt hz_alt,
        by simp; omega, fun x => by rw [actFinWord_append, hwz, hwz]; rfl,
        by change finCyclePerm z (finCyclePerm z z) = y; simp [hcz, c3Fin, hz1, hz2, hy2],
        fun x hx1 hx2 hxz _ => ?_⟩
      change finCyclePerm z (finCyclePerm z x) = x
      have hfx : finCyclePerm z x = x := by simp [hcz, c3Fin, hx1, hx2, hxz]
      rw [hfx, hfx]
    · obtain ⟨hy_alt, wy, hwy_len, hwy⟩ := exists_fin_cycle hy1 hy2
      have hcy := fun x => finCyclePerm_eq_c3Fin y x hy1 hy2
      refine ⟨finCyclePerm y * (finCyclePerm y * finCyclePerm z), wz ++ wy ++ wy,
        Subgroup.mul_mem _ hy_alt (Subgroup.mul_mem _ hy_alt hz_alt), by simp; omega,
        fun x => by simp only [List.append_assoc, actFinWord_append, hwz, hwy]; rfl,
        by change finCyclePerm y (finCyclePerm y (finCyclePerm z z)) = y
           simp [hcz, hcy, c3Fin, hz1, hz2, h21_8.symm], fun x hx1 hx2 hxz hxy => ?_⟩
      change finCyclePerm y (finCyclePerm y (finCyclePerm z x)) = x
      have hfxz : finCyclePerm z x = x := by simp [hcz, c3Fin, hx1, hx2, hxz]
      have hfxy : finCyclePerm y x = x := by simp [hcy, c3Fin, hx1, hx2, hxy]
      rw [hfxz, hfxy, hfxy]

private theorem exists_finWord_of_rest_le {U : Finset (Fin 24)}
    (hU : ∀ x : Fin 24, x ∈ U ↔ x ≠ 21 ∧ x ≠ 8) :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin 24)), σ ∈ alternatingGroup (Fin 24) →
      (U.filter fun x => σ x ≠ x).card ≤ n →
      ∃ w : List (Fin 24), w.length ≤ 39 * n ∧ ∀ x : Fin 24, actFinWord w x = σ x := by
  intro n; induction n with
  | zero =>
    intro σ halt hcard; have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hfixU : ∀ x : Fin 24, x ≠ 21 → x ≠ 8 → σ x = x := fun x hx1 hx2 => by_contra fun hne => by
      have hm : x ∈ U.filter (fun y => σ y ≠ y) :=
        Finset.mem_filter.mpr ⟨(hU x).mpr ⟨hx1, hx2⟩, hne⟩
      rw [h0] at hm; simp at hm
    have hsub : σ.support ⊆ ({21, 8} : Finset (Fin 24)) := fun x hx => by
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact (Equiv.Perm.mem_support.mp hx) (hfixU x hnot.1 hnot.2)
    have hcard_supp : σ.support.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hne2 : σ.support.card ≠ 2 := fun hc => by
      obtain ⟨a, b, hab, hsw⟩ := Equiv.Perm.card_support_eq_two.mp hc
      have hsig := Equiv.Perm.mem_alternatingGroup.mp halt
      rw [hsw, Equiv.Perm.sign_swap hab] at hsig; exact absurd hsig (by decide)
    have h0' : σ.support = ∅ := Finset.card_eq_zero.mp
      (have := Equiv.Perm.card_support_ne_one σ; by omega)
    exact ⟨[], by simp, fun x => by rw [Equiv.Perm.support_eq_empty_iff.mp h0']; rfl⟩
  | succ n ih =>
    intro σ halt hcard; let S := U.filter fun x => σ x ≠ x
    by_cases hS : S.Nonempty
    · obtain ⟨z, hzS⟩ := hS; obtain ⟨hzU, hz_ne⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hz1, hz2⟩ := (hU z).mp hzU
      obtain ⟨φ, ws, hφ_alt, hws_len, hws, hφz, hφ_fix⟩ := exists_fin_step hz1 hz2
      let σ' : Equiv.Perm (Fin 24) := φ⁻¹ * σ; have hσ'z : σ' z = z := perm_inv_eq hφz
      have hsub : (U.filter fun x => σ' x ≠ x) ⊆ S.erase z := fun x hx => by
        obtain ⟨hxU, hx_ne⟩ := Finset.mem_filter.mp hx; obtain ⟨hx1, hx2⟩ := (hU x).mp hxU
        refine Finset.mem_erase.mpr ⟨fun h => hx_ne (h ▸ hσ'z), Finset.mem_filter.mpr
          ⟨hxU, fun hfix => hx_ne (perm_inv_eq ((hφ_fix x hx1 hx2 (fun h => hz_ne (h ▸ hfix))
            (fun h => hz_ne (σ.injective (hfix.trans h) ▸ hfix))).trans hfix.symm))⟩⟩
      have hcard' : (U.filter fun x => σ' x ≠ x).card ≤ n := by
        have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hzS] at h1
        have hSc : S.card ≤ n + 1 := hcard; omega
      obtain ⟨w', hw'_len, hw'⟩ :=
        ih σ' (Subgroup.mul_mem _ (Subgroup.inv_mem _ hφ_alt) halt) hcard'
      exact ⟨w' ++ ws, by simp; omega,
        fun x => by rw [actFinWord_append, hw' x, hws]; exact perm_apply_inv φ (σ x)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      obtain ⟨w', hw'_len, hw'⟩ := ih σ halt (by simp [S, hS])
      exact ⟨w', le_trans hw'_len (by omega), hw'⟩

private def wordTemplate (w : List (Fin 24)) : ClusterMoveTemplate :=
  w.flatMap fun i => schutzeTemplate.conj (octaGen i)
private theorem length_wordTemplate (w : List (Fin 24)) :
    (wordTemplate w).length = 5 * w.length := by
  induction w with | nil => rfl | cons _ is ih =>
    simp only [wordTemplate, List.flatMap_cons, List.length_append, ClusterMoveTemplate.length_conj]
    have h5 : schutzeTemplate.length = 5 := rfl
    rw [h5]; change 5 + (wordTemplate is).length = 5 * (is.length + 1); rw [ih]; omega
private theorem eq_mkFront_of_coords {p : Parity} {L : Type u} {c : Cell p .edgeless L}
    {x y : Layer p L} (hf : c.face = Face.front) (hx : c.coord .x = .inner x)
    (hy : c.coord .y = .inner y) : c = Cell.mkFront x y := by
  apply Cell.ext_coord_edgeless; ext i
  cases i with
  | x => exact hx | y => exact hy | z => rw [← Face.front_axis, ← hf, c.coord_face, hf]; rfl
private theorem not_isCenter_mkFront_of_isPos {p : Parity} {L : Type u} {x : Layer p L}
    (hx : x.IsPos) (y : Layer p L) : ¬ (Cell.mkFront (k := .edgeless) x y).IsCenter := fun hc => by
  have hz : ((Cell.mkFront (k := .edgeless) x y).coord .x).IsZero := hc .x (by simp)
  rw [Cell.mkFront_coord_x, ExtCoord.isZero_inner, Layer.isZero_def] at hz
  have hgx := (Layer.isPos_def x).mp hx; omega

private theorem finSeqPerm_wordTemplate_smul_and_outside {p : Parity} {L : Type u} {x y : Layer p L}
    (hx : x.IsPos) (hy : y.IsNonneg) (w : List (Fin 24)) :
    (∀ g : OctaRot, finSeqPerm ((wordTemplate w).instantiate (k := .edgeless) x y)
      (g • Cell.mkFront x y) = octaGen (actFinWord w (octaToFin g)) • Cell.mkFront x y) ∧
    (∀ d : Cell p .edgeless L, d ∉ clusterSet (Cell.mkFront x y) →
      finSeqPerm ((wordTemplate w).instantiate (k := .edgeless) x y) d = d) := by
  induction w with
  | nil => simp [wordTemplate, actFinWord, octaGen_octaToFin, ClusterMoveTemplate.instantiate]
  | cons i is ih =>
    let g₀ := octaGen i; let c : Cell p .edgeless L := Cell.mkFront x y
    obtain ⟨h1, h2, h3, hother⟩ := schutzeTemplate_effect (L := L) hx hy
    refine ⟨fun g => ?_, fun d hd => ?_⟩
    · have hinj : ∀ a b : OctaRot, a • c = b • c ↔ a = b := fun a b =>
        ⟨OctaRot.smul_left_cancel_of_not_isCenter (not_isCenter_mkFront_of_isPos hx y),
         fun h => h ▸ rfl⟩
      have h1step : finSeqPerm ((schutzeTemplate.conj g₀).instantiate (k := .edgeless) x y)
          (g • c) = stepOcta g₀ g • c := by
        rw [finSeqPerm_conj_instantiate]; dsimp only [octaPerm]
        change g₀ • (finSeqPerm (schutzeTemplate.instantiate x y) (g₀⁻¹ • (g • c))) = _
        rw [smul_smul]; unfold stepOcta; by_cases ha : g = g₀ * baseG1
        · subst ha; simp [h1, mul_smul, c]
        · by_cases hb : g = g₀ * baseG2
          · subst hb; simp [ha, h2, mul_smul, c]
          · by_cases hc3 : g = g₀ * baseG3
            · subst hc3; simp [ha, hb, h3, mul_smul, c]
            · simp only [ha, hb, hc3, ↓reduceIte]
              have hn : ∀ b0, g ≠ g₀ * b0 → (g₀⁻¹ * g) • c ≠ b0 • c := fun b0 hne h =>
                hne (by rw [← (hinj _ _).mp h, ← mul_assoc, mul_inv_cancel, one_mul])
              rw [hother _ (hn _ ha) (hn _ hb) (hn _ hc3), ← mul_smul, ← mul_assoc, mul_inv_cancel,
                one_mul]
      change finSeqPerm (((schutzeTemplate.conj g₀).instantiate x y) ++
        (wordTemplate is).instantiate x y) (g • c) = _
      rw [finSeqPerm_append, Equiv.Perm.mul_apply, h1step, ← octaGen_stepFin i g, ih.1,
        octaToFin_octaGen]; rfl
    · change finSeqPerm (((schutzeTemplate.conj g₀).instantiate x y) ++
        (wordTemplate is).instantiate x y) d = d
      rw [finSeqPerm_append, Equiv.Perm.mul_apply]
      have h1d : finSeqPerm ((schutzeTemplate.conj g₀).instantiate x y) d = d := by
        rw [finSeqPerm_conj_instantiate]
        change g₀ • finSeqPerm (schutzeTemplate.instantiate x y) (g₀⁻¹ • d) = d
        have hn : ∀ g : OctaRot, g₀⁻¹ • d ≠ g • c := fun g heq =>
          hd (mem_clusterSet_iff.mpr ⟨g₀ * g, by rw [mul_smul, ← heq, smul_inv_smul]⟩)
        rw [hother _ (hn _) (hn _) (hn _), smul_inv_smul]
      rw [h1d, ih.2 d hd]

private theorem finSeqPerm_wordTemplate_prop3 {p : Parity} {L : Type u} (w : List (Fin 24))
    (x y : Layer p L) :
    (finSeqPerm ((wordTemplate w).instantiateXFace x) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm ((wordTemplate w).instantiateYFace y) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm (wordTemplate w).instantiateFaceOnly : Equiv.Perm (Cell p .edgeless L)) = 1 := by
  have hgen : ∀ (proj : ClusterMoveStep → FinTwistSeq p .edgeless L),
      (∀ g s, proj (s.1.conj g, s.2.1.conj g, s.2.2.conj g) = (proj s).map (conjTwist g)) →
      finSeqPerm (schutzeTemplate.flatMap proj) = 1 →
      ∀ l : List (Fin 24),
        finSeqPerm ((l.flatMap fun i => schutzeTemplate.conj (octaGen i)).flatMap proj) = 1 :=
    fun proj hconj h1 l => by
      induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, List.flatMap_append, finSeqPerm_append]
        have hmap : (schutzeTemplate.conj (octaGen i)).flatMap proj =
            (schutzeTemplate.flatMap proj).map (conjTwist (octaGen i)) := by
          unfold ClusterMoveTemplate.conj; rw [List.flatMap_map, List.map_flatMap]
          congr 1; funext s; exact hconj _ s
        rw [hmap, finSeqPerm_map_conjTwist, h1, ih]; simp
  have hs3 := schutzeTemplate_prop3 (p := p) (L := L) x y
  exact ⟨hgen _ (fun g _ => by simp [slice_toList_conj, face_toList_conj]) hs3.1 w,
    hgen _ (fun g _ => by simp [slice_toList_conj, face_toList_conj]) hs3.2.1 w,
    hgen _ (fun g _ => by simp [face_toList_conj]) hs3.2.2 w⟩

/-- Universal upper bound on the number of `(aᵢ, bᵢ, cᵢ)` steps in a cluster move solution
(`arXiv:2502.01650v1`, Remark lines 576–578), independent of the cluster and its pattern. -/
def universalClusterSteps : ℕ := 4290

private theorem exists_wordTemplate_solution {p : Parity} (h : ClusterPattern)
    (hh : h.HasFourPerColor) :
    ∃ T : ClusterMoveTemplate, T.length ≤ universalClusterSteps ∧
      IsClusterMoveSolution.{u} (p := p) h T ∧
      (∀ {L : Type u} (x y : Layer p L) (d : Cell p .edgeless L),
        x.IsPos → y.IsNonneg → d ∉ clusterSet (Cell.mkFront x y) →
        finSeqPerm (T.instantiate x y) d = d) := by
  obtain ⟨π, hπ_alt, hπ⟩ := (ClusterPattern.hasFourPerColor_iff_exists_alternating h).mp hh
  let σ : Equiv.Perm (Fin 24) := octaEquiv.permCongr π⁻¹
  have hσ_alt : σ ∈ alternatingGroup (Fin 24) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp (Subgroup.inv_mem _ hπ_alt)
  let U : Finset (Fin 24) := (Finset.univ.erase 8).erase 21
  have hU_mem : ∀ x : Fin 24, x ∈ U ↔ x ≠ 21 ∧ x ≠ 8 := fun x => by simp [U, Finset.mem_erase]
  have hU22 : U.card = 22 := by decide
  obtain ⟨w, hw_len, hw⟩ :=
    exists_finWord_of_rest_le hU_mem 22 σ hσ_alt (hU22 ▸ Finset.card_filter_le U _)
  refine ⟨wordTemplate w, by rw [length_wordTemplate, universalClusterSteps]; omega,
    ⟨?_, ?_, fun x y => finSeqPerm_wordTemplate_prop3 w x y⟩,
    fun x y d hx hy hd => (finSeqPerm_wordTemplate_smul_and_outside hx hy w).2 d hd⟩
  · intro L x y c f hc hx hy hf d hd
    have hc_def := (Cell.inFrontUpperRight_def c).mp hc
    have hx_pos : x.IsPos := (ExtCoord.isPos_inner x).mp (hx ▸ hc_def.2.1)
    have hy_nn : y.IsNonneg := (ExtCoord.isNonneg_inner y).mp (hy ▸ hc_def.2.2.1)
    have hc_eq := eq_mkFront_of_coords hc_def.1 hx hy; subst hc_eq
    obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hd
    rw [act_ofList_eq_permAct, permAct_apply, fSolved_smul_of_inFrontUpperRight hc]
    have hsmul : finSeqPerm ((wordTemplate w).instantiate (k := .edgeless) x y)
        ((π g) • Cell.mkFront x y) = g • Cell.mkFront x y := by
      rw [(finSeqPerm_wordTemplate_smul_and_outside hx_pos hy_nn w).1, hw (octaToFin (π g))]
      dsimp only [σ, octaEquiv]; rw [Equiv.permCongr_apply]
      simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [octaGen_octaToFin, octaGen_octaToFin, perm_inv_apply]
    rw [perm_inv_eq hsmul, hf (π g), hπ (π g), perm_inv_apply]
  · intro L x y c' hx hy hxy _ hc' hx' hy' d hd
    have hc'_eq := eq_mkFront_of_coords ((Cell.inFrontUpperRight_def c').mp hc').1 hx' hy'
    subst hc'_eq
    have hc_fur : (Cell.mkFront (k := .edgeless) x y).InFrontUpperRight :=
      (Cell.inFrontUpperRight_def _).mpr ⟨rfl, (ExtCoord.isPos_inner x).mpr hx,
        (ExtCoord.isNonneg_inner y).mpr hy, not_isCenter_mkFront_of_isPos hx y⟩
    have hdisj : Disjoint (clusterSet (Cell.mkFront (k := .edgeless) x y))
        (clusterSet (Cell.mkFront (k := .edgeless) y x)) := by
      rcases disjoint_or_eq_clusterSet (Cell.mkFront (k := .edgeless) x y)
        (Cell.mkFront (k := .edgeless) y x) with hdisj | heq
      · exact hdisj
      · obtain ⟨_, _, huniq⟩ :=
          existsUnique_inFrontUpperRight_clusterSet (not_isCenter_mkFront_of_isPos hx y)
        have hce := (huniq _ ⟨self_mem_clusterSet _, hc_fur⟩).trans
          (huniq _ ⟨heq ▸ self_mem_clusterSet _, hc'⟩).symm
        have hxe := congrArg (fun z => z.coord .x) hce
        simp only [Cell.mkFront_coord_x, ExtCoord.inner.injEq] at hxe; exact absurd hxe hxy
    exact (finSeqPerm_wordTemplate_smul_and_outside hx hy w).2 d (Set.disjoint_right.mp hdisj hd)

/-- Predicate stating that `T : ClusterMoveTemplate` realizes an even cluster permutation
`π ∈ alternatingGroup OctaRot` (`g • c ↦ π g • c`) at every `(x, y) ∈ D` while satisfying
Properties (II)–(III). -/
structure IsClusterMovePermSolution {p : Parity} (π : Equiv.Perm OctaRot)
    (T : ClusterMoveTemplate) : Prop where
  perm_eq : ∀ {L : Type u} (x y : Layer p L), x.IsPos → y.IsNonneg →
    ∀ g : OctaRot,
      finSeqPerm (T.instantiate (k := .edgeless) x y) (g • Cell.mkFront x y) =
        π g • Cell.mkFront x y
  fixes_outside : ∀ {L : Type u} (x y : Layer p L) (d : Cell p .edgeless L),
    x.IsPos → y.IsNonneg → d ∉ clusterSet (Cell.mkFront x y) →
    finSeqPerm (T.instantiate (k := .edgeless) x y) d = d
  fixes_swap : ∀ {L : Type u} (x y : Layer p L) (c' : Cell p .edgeless L),
    x.IsPos → y.IsNonneg → x ≠ y → ¬ y.IsZero → c'.InFrontUpperRight →
    c'.coord .x = .inner y → c'.coord .y = .inner x →
    ∀ d ∈ clusterSet c', finSeqPerm (T.instantiate x y) d = d
  subseq_id : ∀ {L : Type u} (x y : Layer p L),
    (finSeqPerm (T.instantiateXFace x) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm (T.instantiateYFace y) : Equiv.Perm (Cell p .edgeless L)) = 1 ∧
    (finSeqPerm T.instantiateFaceOnly : Equiv.Perm (Cell p .edgeless L)) = 1

/-- Every even permutation `π ∈ alternatingGroup OctaRot` is realized at all non-center clusters by
a `ClusterMoveTemplate` of length at most `universalClusterSteps` satisfying Properties
(II)–(III) (`arXiv:2502.01650v1`, Section 5, lines 576–578 & 711–713). -/
theorem exists_clusterMovePerm_of_alternating {p : Parity} (π : Equiv.Perm OctaRot)
    (hπ : π ∈ alternatingGroup OctaRot) : ∃ T : ClusterMoveTemplate,
      T.length ≤ universalClusterSteps ∧ IsClusterMovePermSolution.{u} (p := p) π T := by
  let σ : Equiv.Perm (Fin 24) := octaEquiv.permCongr π
  have hσ_alt : σ ∈ alternatingGroup (Fin 24) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp hπ
  let U : Finset (Fin 24) := (Finset.univ.erase 8).erase 21
  have hU_mem : ∀ x : Fin 24, x ∈ U ↔ x ≠ 21 ∧ x ≠ 8 := fun x => by simp [U, Finset.mem_erase]
  have hU22 : U.card = 22 := by decide
  obtain ⟨w, hw_len, hw⟩ :=
    exists_finWord_of_rest_le hU_mem 22 σ hσ_alt (hU22 ▸ Finset.card_filter_le U _)
  refine ⟨wordTemplate w, by rw [length_wordTemplate, universalClusterSteps]; omega,
    ⟨?_, ?_, ?_, fun x y => finSeqPerm_wordTemplate_prop3 w x y⟩⟩
  · intro L x y hx hy g
    rw [(finSeqPerm_wordTemplate_smul_and_outside hx hy w).1, hw (octaToFin g)]
    dsimp only [σ, octaEquiv]; rw [Equiv.permCongr_apply]
    simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [octaGen_octaToFin, octaGen_octaToFin]
  · intro L x y d hx hy hd
    exact (finSeqPerm_wordTemplate_smul_and_outside hx hy w).2 d hd
  · intro L x y c' hx hy hxy _ hc' hx' hy' d hd
    have hc'_eq := eq_mkFront_of_coords ((Cell.inFrontUpperRight_def c').mp hc').1 hx' hy'
    subst hc'_eq
    have hc_fur : (Cell.mkFront (k := .edgeless) x y).InFrontUpperRight :=
      (Cell.inFrontUpperRight_def _).mpr ⟨rfl, (ExtCoord.isPos_inner x).mpr hx,
        (ExtCoord.isNonneg_inner y).mpr hy, not_isCenter_mkFront_of_isPos hx y⟩
    have hdisj : Disjoint (clusterSet (Cell.mkFront (k := .edgeless) x y))
        (clusterSet (Cell.mkFront (k := .edgeless) y x)) := by
      rcases disjoint_or_eq_clusterSet (Cell.mkFront (k := .edgeless) x y)
        (Cell.mkFront (k := .edgeless) y x) with hdisj | heq
      · exact hdisj
      · obtain ⟨_, _, huniq⟩ :=
          existsUnique_inFrontUpperRight_clusterSet (not_isCenter_mkFront_of_isPos hx y)
        have hce := (huniq _ ⟨self_mem_clusterSet _, hc_fur⟩).trans
          (huniq _ ⟨heq ▸ self_mem_clusterSet _, hc'⟩).symm
        have hxe := congrArg (fun z => z.coord .x) hce
        simp only [Cell.mkFront_coord_x, ExtCoord.inner.injEq] at hxe; exact absurd hxe hxy
    exact (finSeqPerm_wordTemplate_smul_and_outside hx hy w).2 d (Set.disjoint_right.mp hdisj hd)

/-- Existence of universally bounded cluster move solutions (`arXiv:2502.01650v1`, lines 547–548
and Remark lines 576–578): every legal 4-per-color cluster pattern `h` admits a
`ClusterMoveTemplate` of length at most `universalClusterSteps` solving `h` with Properties
(I)–(III). -/
theorem exists_clusterMoveSolution_of_hasFourPerColor {p : Parity} (h : ClusterPattern)
    (hh : h.HasFourPerColor) : ∃ T : ClusterMoveTemplate,
      T.length ≤ universalClusterSteps ∧ IsClusterMoveSolution.{u} (p := p) h T := by
  obtain ⟨T, hlen, hsol, _⟩ := exists_wordTemplate_solution.{u} (p := p) h hh
  exact ⟨T, hlen, hsol⟩

/-- **Lemma 14** (`lemma:cluster_solution`, `arXiv:2502.01650v1`, Section 5, lines 355–358):
for any legal accessible configuration `f` of the edgeless cube $\mathcal{Q}_L$ and any non-center
cluster `clusterSet c₀` with Front Upper-Right representative `c ∈ clusterSet c₀` having
coordinates `(α, β, +∞)`, there exists a finite twist sequence `l` using only face twists and
slice twists in layers `±α, ±β` that solves `clusterSet c₀` and leaves all other cells unchanged. -/
theorem lemma_cluster_solution {p : Parity} {L : Type u}
    {f : Config p .edgeless L} (hacc : IsAccessible f) (hleg : f.IsLegal)
    {c₀ c : Cell p .edgeless L} (hc_mem : c ∈ clusterSet c₀) (hc_fur : c.InFrontUpperRight)
    {α β : Layer p L} (hx : c.coord .x = .inner α) (hy : c.coord .y = .inner β) :
    ∃ l : FinTwistSeq p .edgeless L,
      (∀ t ∈ l, t.slice.IsExtreme ∨ t.slice = .inner α ∨ t.slice = .inner (-α) ∨
        t.slice = .inner β ∨ t.slice = .inner (-β)) ∧
      (∀ d ∈ clusterSet c₀, (BasicSeq.ofList l).act f d = fSolved d) ∧
      (∀ d, d ∉ clusterSet c₀ → (BasicSeq.ofList l).act f d = f d) := by
  have hc_eq_set : clusterSet c = clusterSet c₀ := clusterSet_eq_iff.mpr hc_mem
  have hc_def := (Cell.inFrontUpperRight_def c).mp hc_fur
  have hα_pos : α.IsPos := (ExtCoord.isPos_inner α).mp (hx ▸ hc_def.2.1)
  have hβ_nn : β.IsNonneg := (ExtCoord.isNonneg_inner β).mp (hy ▸ hc_def.2.2.1)
  have hc_mk := eq_mkFront_of_coords hc_def.1 hx hy
  obtain ⟨T, _, hsol, hout⟩ := exists_wordTemplate_solution.{u} (p := p)
    (clusterPatternOf f c) (hasFourPerColor_clusterPatternOf hacc hleg hc_def.2.2.2)
  refine ⟨T.instantiate α β, fun t ht => ClusterMoveTemplate.slice_of_mem_instantiate ht,
    fun d hd => hsol.1 α β c f hc_fur hx hy (eq_some_clusterPatternOf_of_isLegal hleg c) d
      (hc_eq_set.symm ▸ hd),
    fun d hd => ?_⟩
  rw [← hc_eq_set, hc_mk] at hd
  rw [act_ofList_eq_permAct, permAct_apply, perm_inv_eq (hout α β d hα_pos hβ_nn hd)]

end Papers.arxiv_2502_01650
