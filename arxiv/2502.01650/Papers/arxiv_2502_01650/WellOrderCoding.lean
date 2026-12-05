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

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2502_01650.TransfiniteSeq
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Infinitary Rubik's Cubes: Coding Well-Orders into Accessible Configurations

Transfinite twist-finite move sequences coding arbitrary strict well-orders on $L$ into legal
accessible configurations of $\bar{\mathcal{Q}}_L$, $\mathcal{Q}_L$, and their even-parity
counterparts, Front-face quadrant color formulas, injectivity on well-orders, and embeddings from
$[\lvert L \rvert, \lvert L \rvert^+)$ into legal accessible configurations under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_01650.codeWellOrderSeq`, `Papers.arxiv_2502_01650.codeWellOrderConfig`:
  transfinite sequence of length $2 \cdot \theta$ applying $T_{x,+\alpha_\xi}$ then
  $T_{y,+\alpha_\xi}$ along a well-order $r$ on $L$, and the resulting configuration.
* `Papers.arxiv_2502_01650.isTwistFinite_codeWellOrderSeq`,
  `Papers.arxiv_2502_01650.isUniversallyConvergent_codeWellOrderSeq`,
  `Papers.arxiv_2502_01650.isLegal_codeWellOrderConfig`,
  `Papers.arxiv_2502_01650.isAccessible_codeWellOrderConfig`: twist-finiteness, universal
  convergence, legality, and accessibility.
* `Papers.arxiv_2502_01650.frontInnerCell`,
  `Papers.arxiv_2502_01650.rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange`: Front-face
  quadrant and off-diagonal color characterization decoding $r$.
* `Papers.arxiv_2502_01650.codeWellOrderConfig_injective`,
  `Papers.arxiv_2502_01650.wellOrderOrdinalEmbedding`,
  `Papers.arxiv_2502_01650.edgedWellOrderOrdinalEmbedding`,
  `Papers.arxiv_2502_01650.edgelessWellOrderOrdinalEmbedding`: injectivity on well-orders and
  embeddings from $[\lvert L \rvert, \lvert L \rvert^+)$ into legal accessible configurations.

## Source correspondence

* `sec:coding_orders` (`arXiv:2502.01650v1`, Section 7, Observation 20 and Figure
  `fig:WO_encoding`, lines 806–866): coding well-orders of $L$ into accessible configurations of
  $\bar{\mathcal{Q}}_L$ and $\mathcal{Q}_L$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01650

open Cardinal

universe u v

/-! ### Private ordinal and trace stabilization helpers -/

private theorem ord_lt_add_one (a : Ordinal.{u}) : a < a + 1 :=
  Order.succ_eq_add_one a ▸ Order.lt_succ a

private theorem ord_le_of_lt_add_one {a b : Ordinal.{u}} (h : a < b + 1) : a ≤ b := by
  rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at h

private theorem ord_add_one_le_of_lt {a b : Ordinal.{u}} (h : a < b) : a + 1 ≤ b := by
  rwa [← Order.succ_eq_add_one, Order.succ_le_iff]

private theorem ord_succ_lt_of_limit {a l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (ha : a < l) :
    a + 1 < l := Order.succ_eq_add_one a ▸ hl.succ_lt ha

private theorem one_lt_two_ord : (1 : Ordinal.{u}) < 2 :=
  one_add_one_eq_two (R := Ordinal.{u}) ▸ ord_lt_add_one 1

private theorem two_pos_ord : (0 : Ordinal.{u}) < 2 := zero_lt_one.trans one_lt_two_ord

private theorem two_ne_zero_ord : (2 : Ordinal.{u}) ≠ 0 := two_pos_ord.ne'

private theorem mod_two_eq_zero_or_one (η : Ordinal.{u}) : η % 2 = 0 ∨ η % 2 = 1 := by
  have hlt : η % 2 < 1 + 1 := by
    rw [one_add_one_eq_two]; exact Ordinal.mod_lt η two_ne_zero_ord
  rcases eq_or_ne (η % 2) 0 with h0 | hne
  · exact Or.inl h0
  · exact Or.inr (le_antisymm (ord_le_of_lt_add_one hlt)
      (by simpa using ord_add_one_le_of_lt (pos_iff_ne_zero.mpr hne)))

private theorem two_mul_lt_two_mul {ξ θ : Ordinal.{u}} (hξ : ξ < θ) :
    (2 : Ordinal.{u}) * ξ < (2 : Ordinal.{u}) * θ :=
  Ordinal.lt_mul_iff.mpr ⟨ξ, hξ, 0, two_pos_ord, (add_zero _).symm⟩

private theorem two_mul_add_one_lt_two_mul {ξ θ : Ordinal.{u}} (hξ : ξ < θ) :
    (2 : Ordinal.{u}) * ξ + 1 < (2 : Ordinal.{u}) * θ :=
  Ordinal.lt_mul_iff.mpr ⟨ξ, hξ, 1, one_lt_two_ord, rfl⟩

private theorem two_mul_add_one_add_one (ξ : Ordinal.{u}) :
    ((2 : Ordinal.{u}) * ξ + 1) + 1 = (2 : Ordinal.{u}) * (ξ + 1) := by
  rw [add_assoc, one_add_one_eq_two, mul_add, mul_one]

private theorem two_mul_succ_le_two_mul {ξ θ : Ordinal.{u}} (hξ : ξ < θ) :
    (2 : Ordinal.{u}) * (ξ + 1) ≤ (2 : Ordinal.{u}) * θ :=
  mul_le_mul_right (ord_add_one_le_of_lt hξ) 2

private theorem lt_div_two_of_two_mul_succ_le {ξ η : Ordinal.{u}}
    (h : (2 : Ordinal.{u}) * (ξ + 1) ≤ η) : ξ < η / 2 := by
  have hle : ξ + 1 ≤ η / 2 := (Ordinal.mul_le_iff_le_div two_ne_zero_ord).mp h
  rwa [← Order.succ_eq_add_one, Order.succ_le_iff] at hle

private theorem le_div_two_of_two_mul_add_one_le {ξ η : Ordinal.{u}}
    (h : (2 : Ordinal.{u}) * ξ + 1 ≤ η) : ξ ≤ η / 2 :=
  (Ordinal.mul_le_iff_le_div two_ne_zero_ord).mp (le_self_add.trans h)

private theorem lt_div_two_of_two_mul_add_one_le_of_mod_zero {ξ η : Ordinal.{u}}
    (h : (2 : Ordinal.{u}) * ξ + 1 ≤ η) (hmod : η % 2 = 0) : ξ < η / 2 := by
  refine lt_of_le_of_ne (le_div_two_of_two_mul_add_one_le h) fun heq => ?_
  have hd := Ordinal.div_add_mod η 2; rw [← heq, hmod, add_zero] at hd
  exact (not_le_of_gt (ord_lt_add_one ((2 : Ordinal.{u}) * ξ))) (hd.symm ▸ h)

private theorem trace_eq_of_forall_Ico {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) (c : Cell p k L) {α₀ β : Ordinal.{u}}
    (hαβ : α₀ ≤ β)
    (hmiss : ∀ η, α₀ ≤ η → η < β → ∀ hη : η < s.len,
      c.coord (s.moves ⟨η, hη⟩).axis ≠ (s.moves ⟨η, hη⟩).slice) :
    s.trace f₀ β c = s.trace f₀ α₀ c := by
  revert hαβ hmiss; refine Ordinal.limitRecOn β ?_ ?_ ?_
  · intro hα0 _; rw [nonpos_iff_eq_zero.mp hα0]
  · intro η ih hαη1 hmiss
    rcases eq_or_lt_of_le hαη1 with rfl | hlt
    · rfl
    · have hαη : α₀ ≤ η := ord_le_of_lt_add_one hlt
      have hstep : s.trace f₀ (η + 1) c = s.trace f₀ η c := by
        by_cases hη : η < s.len
        · rw [BasicSeq.trace_add_one_of_lt s f₀ hη, permAct_apply, ← BasicTwist.toPerm_inv,
            BasicTwist.toPerm_apply_of_ne]
          simpa using hmiss η hαη (ord_lt_add_one η) hη
        · rw [BasicSeq.trace_add_one_of_ge s f₀ (le_of_not_gt hη)]
      rw [hstep]; exact ih hαη fun ζ hζ₁ hζ₂ => hmiss ζ hζ₁ (hζ₂.trans (ord_lt_add_one η))
  · intro l hl ih hαl hmiss
    rcases eq_or_lt_of_le hαl with rfl | hlt
    · rfl
    · have hconst : ∀ ξ < l, α₀ ≤ ξ → s.trace f₀ ξ c = s.trace f₀ α₀ c := fun ξ hξ hαξ =>
        ih ξ hξ hαξ fun ζ hζ₁ hζ₂ => hmiss ζ hζ₁ (hζ₂.trans hξ)
      rw [BasicSeq.trace_limit s f₀ hl c]
      cases hv : s.trace f₀ α₀ c with
      | none =>
        rw [limitCellVal_eq_none_iff]; intro x α hα
        refine ⟨max α α₀, max_lt hα hlt, le_max_left α α₀, ?_⟩
        rw [hconst (max α α₀) (max_lt hα hlt) (le_max_right α α₀), hv]; simp
      | some x =>
        rw [limitCellVal_eq_some_iff]
        exact ⟨α₀, hlt, fun ξ hξ hαξ => (hconst ξ hξ hαξ).trans hv⟩

/-! ### Transfinite twist-finite sequence coding a strict well-order -/

/-- Transfinite move sequence of length $2 \cdot \mathrm{type}(r)$ coding a strict well-order `r`
on `L`: stage $2\xi$ applies $T_{x,+\alpha_\xi}$ and stage $2\xi + 1$ applies $T_{y,+\alpha_\xi}$
for $\alpha_\xi = \mathrm{enum}\;r\;\xi$. -/
noncomputable def codeWellOrderSeq (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] : BasicSeq p k L where
  len := (2 : Ordinal.{u}) * Ordinal.type r
  moves i :=
    let α := Ordinal.enum r ⟨i.1 / 2, (Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp i.2⟩
    if i.1 % 2 = 0 then ⟨.x, .inner (.pos α), .one⟩ else ⟨.y, .inner (.pos α), .one⟩

@[simp] theorem codeWellOrderSeq_len (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    (codeWellOrderSeq p k r).len = (2 : Ordinal.{u}) * Ordinal.type r := by rfl

private theorem codeWellOrderSeq_moves_apply (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] (i : Set.Iio (codeWellOrderSeq p k r).len) :
    (codeWellOrderSeq p k r).moves i =
      let α := Ordinal.enum r ⟨i.1 / 2,
        (Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp ((codeWellOrderSeq_len p k r) ▸ i.2)⟩
      if i.1 % 2 = 0 then ⟨.x, .inner (.pos α), .one⟩ else ⟨.y, .inner (.pos α), .one⟩ := by rfl

theorem two_mul_lt_codeWellOrderSeq_len (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r) :
    (2 : Ordinal.{u}) * ξ < (codeWellOrderSeq p k r).len :=
  (codeWellOrderSeq_len p k r).symm ▸ two_mul_lt_two_mul hξ

theorem two_mul_add_one_lt_codeWellOrderSeq_len (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r) :
    (2 : Ordinal.{u}) * ξ + 1 < (codeWellOrderSeq p k r).len :=
  (codeWellOrderSeq_len p k r).symm ▸ two_mul_add_one_lt_two_mul hξ

@[simp] theorem codeWellOrderSeq_moves_even (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r)
    (hη : (2 : Ordinal.{u}) * ξ < (codeWellOrderSeq p k r).len :=
      two_mul_lt_codeWellOrderSeq_len p k r hξ) :
    (codeWellOrderSeq p k r).moves ⟨(2 : Ordinal.{u}) * ξ, hη⟩ =
      ⟨.x, .inner (.pos (Ordinal.enum r ⟨ξ, hξ⟩)), .one⟩ := by
  rw [codeWellOrderSeq_moves_apply]
  simp [Ordinal.mul_div_cancel ξ two_ne_zero_ord, Ordinal.mul_mod 2 ξ]

@[simp] theorem codeWellOrderSeq_moves_odd (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r)
    (hη : (2 : Ordinal.{u}) * ξ + 1 < (codeWellOrderSeq p k r).len :=
      two_mul_add_one_lt_codeWellOrderSeq_len p k r hξ) :
    (codeWellOrderSeq p k r).moves ⟨(2 : Ordinal.{u}) * ξ + 1, hη⟩ =
      ⟨.y, .inner (.pos (Ordinal.enum r ⟨ξ, hξ⟩)), .one⟩ := by
  rw [codeWellOrderSeq_moves_apply]
  have hdiv : ((2 : Ordinal.{u}) * ξ + 1) / 2 = ξ := by
    rw [Ordinal.mul_add_div ξ two_ne_zero_ord 1, Ordinal.div_eq_zero_of_lt one_lt_two_ord,
      add_zero]
  simp [hdiv, Ordinal.mod_eq_of_lt one_lt_two_ord]

/-- Configuration obtained by applying `codeWellOrderSeq p k r` to `fSolved`. -/
noncomputable def codeWellOrderConfig (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] : Config p k L :=
  (codeWellOrderSeq p k r).act fSolved

theorem codeWellOrderConfig_def (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    codeWellOrderConfig p k r = (codeWellOrderSeq p k r).act fSolved := by rfl

/-- Every basic twist in `codeWellOrderSeq p k r` is distinct. -/
theorem moves_codeWellOrderSeq_injective (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    Function.Injective (codeWellOrderSeq p k r).moves := by
  intro i j hij
  have hslice := congr_arg BasicTwist.slice hij
  have haxis := congr_arg BasicTwist.axis hij
  rw [codeWellOrderSeq_moves_apply, codeWellOrderSeq_moves_apply] at hslice haxis
  have hi_lt : i.1 / 2 < Ordinal.type r :=
    (Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp ((codeWellOrderSeq_len p k r) ▸ i.2)
  have hj_lt : j.1 / 2 < Ordinal.type r :=
    (Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp ((codeWellOrderSeq_len p k r) ▸ j.2)
  have hsl : Ordinal.enum r ⟨i.1 / 2, hi_lt⟩ = Ordinal.enum r ⟨j.1 / 2, hj_lt⟩ := by
    split_ifs at hslice <;> simp only [ExtCoord.inner.injEq] at hslice <;>
      exact Layer.pos_injective hslice
  have hdiv : i.1 / 2 = j.1 / 2 := congr_arg Subtype.val (Ordinal.enum_inj.mp hsl)
  have hmod : i.1 % 2 = j.1 % 2 := by
    rcases mod_two_eq_zero_or_one i.1 with hi0 | hi1 <;>
      rcases mod_two_eq_zero_or_one j.1 with hj0 | hj1
    · exact hi0.trans hj0.symm
    · simp [hi0, hj1] at haxis
    · simp [hi1, hj0] at haxis
    · exact hi1.trans hj1.symm
  ext; rw [← Ordinal.div_add_mod i.1 2, ← Ordinal.div_add_mod j.1 2, hdiv, hmod]

/-- `codeWellOrderSeq p k r` is twist-finite (each basic twist appears at most once). -/
theorem isTwistFinite_codeWellOrderSeq (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    (codeWellOrderSeq p k r).IsTwistFinite := by
  rw [BasicSeq.isTwistFinite_def]
  exact fun _ => Set.Subsingleton.finite fun _ hi _ hj =>
    moves_codeWellOrderSeq_injective p k r (hi.trans hj.symm)

private noncomputable def coordStageBound {p : Parity} {L : Type u} (r : L → L → Prop)
    [IsWellOrder L r] (l : Ordinal.{u}) : Axis → ExtCoord p L → Ordinal.{u}
  | .x, .inner (.pos a) => by
    classical
    exact if (2 : Ordinal.{u}) * Ordinal.typein r a < l
      then (2 : Ordinal.{u}) * Ordinal.typein r a + 1 else 0
  | .y, .inner (.pos b) => by
    classical
    exact if (2 : Ordinal.{u}) * Ordinal.typein r b + 1 < l
      then ((2 : Ordinal.{u}) * Ordinal.typein r b + 1) + 1 else 0
  | _, _ => 0

private theorem coordStageBound_lt {p : Parity} {L : Type u} (r : L → L → Prop) [IsWellOrder L r]
    {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    ∀ (ax : Axis) (z : ExtCoord p L), coordStageBound r l ax z < l
  | .x, .inner (.pos _) => by
    simp only [coordStageBound]; split_ifs with h
    · exact ord_succ_lt_of_limit hl h
    · exact hl.bot_lt
  | .y, .inner (.pos _) => by
    simp only [coordStageBound]; split_ifs with h
    · exact ord_succ_lt_of_limit hl h
    · exact hl.bot_lt
  | .x, .negInf | .x, .posInf | .x, .inner (.neg _) | .x, .inner (.zero _)
  | .y, .negInf | .y, .posInf | .y, .inner (.neg _) | .y, .inner (.zero _)
  | .z, _ => hl.bot_lt

/-- At every ordinal stage `o`, the trace of `codeWellOrderSeq p k r` over any legal initial
labelling `f₀` remains legal. -/
theorem isLegal_trace_codeWellOrderSeq (p : Parity) (k : CubeKind) {L : Type u} {X : Type v}
    (r : L → L → Prop) [IsWellOrder L r] {f₀ : Labelling p k L X} (hf₀ : f₀.IsLegal)
    (o : Ordinal.{u}) : ((codeWellOrderSeq p k r).trace f₀ o).IsLegal := by
  let s := codeWellOrderSeq p k r
  refine Ordinal.limitRecOn o (by simpa [s] using hf₀) (fun η ih => ?_) (fun l hl ih => ?_)
  · by_cases hη : η < s.len
    · rw [BasicSeq.trace_add_one_of_lt s f₀ hη, isLegal_permAct_iff]; exact ih
    · rw [BasicSeq.trace_add_one_of_ge s f₀ (le_of_not_gt hη)]; exact ih
  · rw [Labelling.isLegal_def]; intro c
    let α₀ := max (coordStageBound r l .x (c.coord .x)) (coordStageBound r l .y (c.coord .y))
    have hα₀ : α₀ < l := max_lt (coordStageBound_lt r hl .x _) (coordStageBound_lt r hl .y _)
    rw [trace_eq_of_forall_Ico s f₀ c hα₀.le fun η hαη hηl hη hc => by
      change c.coord ((codeWellOrderSeq p k r).moves ⟨η, hη⟩).axis = _ at hc
      rw [codeWellOrderSeq_moves_apply] at hc
      rcases mod_two_eq_zero_or_one η with hmod0 | hmod1
      · simp only [hmod0, ↓reduceIte] at hc
        have hη_eq : (2 : Ordinal.{u}) * (η / 2) = η := by
          have hd := Ordinal.div_add_mod η 2; rwa [hmod0, add_zero] at hd
        have hbx : coordStageBound r l .x (c.coord .x) = η + 1 := by
          rw [hc]; simp [coordStageBound, hη_eq, hηl]
        exact not_lt_of_ge (hbx ▸ (le_max_left _ _).trans hαη) (ord_lt_add_one η)
      · have hne0 : η % 2 ≠ 0 := by rw [hmod1]; exact one_ne_zero
        simp only [hne0, ↓reduceIte] at hc
        have hη_eq : (2 : Ordinal.{u}) * (η / 2) + 1 = η := by
          have hd := Ordinal.div_add_mod η 2; rwa [hmod1] at hd
        have hby : coordStageBound r l .y (c.coord .y) = η + 1 := by
          rw [hc]; simp [coordStageBound, hη_eq, hηl]
        exact not_lt_of_ge (hby ▸ (le_max_right _ _).trans hαη) (ord_lt_add_one η)]
    exact (Labelling.isLegal_def _).mp (ih α₀ hα₀) c

/-- `codeWellOrderSeq p k r` converges over every legal initial labelling `f₀`. -/
theorem isConvergentOver_codeWellOrderSeq (p : Parity) (k : CubeKind) {L : Type u} {X : Type v}
    (r : L → L → Prop) [IsWellOrder L r] {f₀ : Labelling p k L X} (hf₀ : f₀.IsLegal) :
    (codeWellOrderSeq p k r).IsConvergentOver f₀ := by
  rw [BasicSeq.isConvergentOver_def, BasicSeq.act_def]
  exact isLegal_trace_codeWellOrderSeq p k r hf₀ _

/-- `codeWellOrderSeq p k r` is universally convergent. -/
theorem isUniversallyConvergent_codeWellOrderSeq (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    (codeWellOrderSeq p k r).IsUniversallyConvergent := by
  rw [BasicSeq.isUniversallyConvergent_def]
  exact (BasicSeq.isConvergentOver_def _ _).mp
    (isConvergentOver_codeWellOrderSeq p k r isLegal_idLabelling)

/-- `codeWellOrderConfig p k r` is a legal configuration (every cell has a well-defined color). -/
theorem isLegal_codeWellOrderConfig (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] : (codeWellOrderConfig p k r).IsLegal := by
  rw [codeWellOrderConfig_def]
  exact (BasicSeq.isConvergentOver_def _ _).mp
    (isConvergentOver_codeWellOrderSeq p k r isLegal_fSolved)

/-- `codeWellOrderConfig p k r` is accessible from `fSolved` in $2 \cdot \mathrm{type}(r)$ moves. -/
theorem isAccessibleIn_codeWellOrderConfig (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] :
    IsAccessibleIn fSolved (codeWellOrderConfig p k r) ((2 : Ordinal.{u}) * Ordinal.type r) :=
  (isAccessibleIn_def _ _ _).mpr ⟨codeWellOrderSeq p k r, (codeWellOrderSeq_len p k r).le,
    (codeWellOrderConfig_def p k r).symm⟩

/-- `codeWellOrderConfig p k r` is an accessible configuration. -/
theorem isAccessible_codeWellOrderConfig (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] : IsAccessible (codeWellOrderConfig p k r) := by
  rw [isAccessible_def, isAccessibleFrom_def]
  exact ⟨codeWellOrderSeq p k r, (codeWellOrderConfig_def p k r).symm⟩

/-! ### Front-face cells and intermediate pristine-layer invariants -/

/-- Internal cell `(x, y, +∞)` on `Face.front` with tangential layer coordinates `x` and `y`. -/
def frontInnerCell (p : Parity) (k : CubeKind) {L : Type u} (x y : Layer p L) : Cell p k L :=
  Cell.mkFront x y

theorem frontInnerCell_def (p : Parity) (k : CubeKind) {L : Type u} (x y : Layer p L) :
    frontInnerCell p k x y = Cell.mkFront x y := by rfl

@[simp] theorem frontInnerCell_face (p : Parity) (k : CubeKind) {L : Type u} (x y : Layer p L) :
    (frontInnerCell p k x y).face = Face.front := by rfl

@[simp] theorem frontInnerCell_coord_x (p : Parity) (k : CubeKind) {L : Type u}
    (x y : Layer p L) : (frontInnerCell p k x y).coord .x = .inner x := by rfl

@[simp] theorem frontInnerCell_coord_y (p : Parity) (k : CubeKind) {L : Type u}
    (x y : Layer p L) : (frontInnerCell p k x y).coord .y = .inner y := by rfl

@[simp] theorem frontInnerCell_coord_z (p : Parity) (k : CubeKind) {L : Type u}
    (x y : Layer p L) : (frontInnerCell p k x y).coord .z = .posInf := by rfl

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem rotCell_x_inv_frontInnerCell (p : Parity) (k : CubeKind) {L : Type u}
    (x y : Layer p L) :
    (rotCell .x)⁻¹ (frontInnerCell p k x y) = Cell.ofFacePlane (k := k) Face.up (-y) x := by
  apply (rotCell .x).injective; rw [perm_apply_inv]
  have hx : (Cell.ofFacePlane (k := k) Face.up (-y) x).coord .x = .inner x :=
    Cell.ofFacePlane_coord_prev Face.up (-y) x
  have hy : (Cell.ofFacePlane (k := k) Face.up (-y) x).coord .y = .posInf := by
    simpa using Cell.ofFacePlane_coord_axis (k := k) Face.up (-y) x
  have hz : (Cell.ofFacePlane (k := k) Face.up (-y) x).coord .z = .inner (-y) :=
    Cell.ofFacePlane_coord_next Face.up (-y) x
  refine Cell.ext ?_ (by rw [frontInnerCell_def]; rfl)
  ext i; cases i <;> simp [hx, hy, hz]

private theorem rotCell_y_inv_frontInnerCell (p : Parity) (k : CubeKind) {L : Type u}
    (x y : Layer p L) :
    (rotCell .y)⁻¹ (frontInnerCell p k x y) = Cell.ofFacePlane (k := k) Face.left y x := by
  apply (rotCell .y).injective; rw [perm_apply_inv]
  have hx : (Cell.ofFacePlane (k := k) Face.left y x).coord .x = .negInf := by
    simpa using Cell.ofFacePlane_coord_axis (k := k) Face.left y x
  have hy : (Cell.ofFacePlane (k := k) Face.left y x).coord .y = .inner y :=
    Cell.ofFacePlane_coord_next Face.left y x
  have hz : (Cell.ofFacePlane (k := k) Face.left y x).coord .z = .inner x :=
    Cell.ofFacePlane_coord_prev Face.left y x
  refine Cell.ext ?_ (by rw [frontInnerCell_def]; rfl)
  ext i; cases i <;> simp [hx, hy, hz]

private theorem permAct_quarterTurn_one_apply {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (ax : Axis) (sl : ExtCoord p L) (f : Labelling p k L X) {c : Cell p k L}
    (hc : c.coord ax = sl) :
    permAct (BasicTwist.mk ax sl .one).toPerm f c = f ((rotCell ax)⁻¹ c) := by
  have hd : ((rotCell ax)⁻¹ c).coord ax = sl := by
    have hself := rotCell_coord_self ax ((rotCell ax)⁻¹ c)
    rw [perm_apply_inv] at hself; exact hself.symm.trans hc
  have hperm : (BasicTwist.mk ax sl .one).toPerm ((rotCell ax)⁻¹ c) = c := by
    rw [BasicTwist.toPerm_def, TwistPower.toNat_one, pow_one, quarterTurn_apply_of_eq ax sl hd,
      perm_apply_inv]
  have hinv : (BasicTwist.mk ax sl .one).toPerm⁻¹ c = (rotCell ax)⁻¹ c :=
    (BasicTwist.mk ax sl .one).toPerm.injective (by rw [perm_apply_inv, hperm])
  rw [permAct_apply, hinv]

/-- Before stage $2\xi$, the $x = +\alpha_\xi$ layer of `Face.up` is untouched and retains its
solved color `.blue`. -/
theorem trace_codeWellOrderSeq_up_pos_eq_blue (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r)
    {u : Cell p k L} (hface : u.face = Face.up)
    (hx : u.coord .x = .inner (.pos (Ordinal.enum r ⟨ξ, hξ⟩))) :
    (codeWellOrderSeq p k r).trace fSolved ((2 : Ordinal.{u}) * ξ) u = some .blue := by
  have hy : u.coord .y = .posInf := by have hcf := u.coord_face; rw [hface] at hcf; simpa using hcf
  rw [trace_eq_of_forall_Ico _ _ u zero_le fun η _ hηξ _ hc => by
    rw [codeWellOrderSeq_moves_apply] at hc
    rcases mod_two_eq_zero_or_one η with hmod0 | hmod1
    · simp only [hmod0, ↓reduceIte, hx] at hc
      have heq := Ordinal.enum_inj.mp (Layer.pos_injective (ExtCoord.inner.inj hc)).symm
      exact ((Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp hηξ).ne (congr_arg Subtype.val heq)
    · have hne0 : η % 2 ≠ 0 := by rw [hmod1]; exact one_ne_zero
      simp only [hne0, ↓reduceIte, hy] at hc; exact absurd hc (by simp)]
  rw [BasicSeq.trace_zero, fSolved_apply, hface, faceColor_up]

/-- Before stage $2\xi + 1$, the $y = +\alpha_\xi$ layer of `Face.left` is untouched and retains
its solved color `.orange`. -/
theorem trace_codeWellOrderSeq_left_pos_eq_orange (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.type r)
    {w : Cell p k L} (hface : w.face = Face.left)
    (hy : w.coord .y = .inner (.pos (Ordinal.enum r ⟨ξ, hξ⟩))) :
    (codeWellOrderSeq p k r).trace fSolved ((2 : Ordinal.{u}) * ξ + 1) w = some .orange := by
  have hx : w.coord .x = .negInf := by have hcf := w.coord_face; rw [hface] at hcf; simpa using hcf
  rw [trace_eq_of_forall_Ico _ _ w zero_le fun η _ hηξ _ hc => by
    rw [codeWellOrderSeq_moves_apply] at hc
    rcases mod_two_eq_zero_or_one η with hmod0 | hmod1
    · simp only [hmod0, ↓reduceIte, hx] at hc; exact absurd hc (by simp)
    · have hne0 : η % 2 ≠ 0 := by rw [hmod1]; exact one_ne_zero
      simp only [hne0, ↓reduceIte, hy] at hc
      have heq : η / 2 = ξ := congr_arg Subtype.val
        (Ordinal.enum_inj.mp (Layer.pos_injective (ExtCoord.inner.inj hc)).symm)
      have hd := Ordinal.div_add_mod η 2; rw [heq, hmod1] at hd; exact hηξ.ne hd.symm]
  rw [BasicSeq.trace_zero, fSolved_apply, hface, faceColor_left]

private theorem codeWellOrderConfig_front_eq_orange_of_enum (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] {x : Layer p L} {ξ : Ordinal.{u}}
    (hξ : ξ < Ordinal.type r)
    (hx : ∀ ν, ξ < ν → ∀ hν : ν < Ordinal.type r, x ≠ .pos (Ordinal.enum r ⟨ν, hν⟩)) :
    codeWellOrderConfig p k r
      (frontInnerCell p k x (.pos (Ordinal.enum r ⟨ξ, hξ⟩))) = some .orange := by
  rw [codeWellOrderConfig_def, BasicSeq.act_def]
  have hle : (2 : Ordinal.{u}) * (ξ + 1) ≤ (codeWellOrderSeq p k r).len := by
    rw [codeWellOrderSeq_len]; exact two_mul_succ_le_two_mul hξ
  rw [trace_eq_of_forall_Ico _ _ _ hle fun η hξη _ hη hc => by
    have hlt : ξ < η / 2 := lt_div_two_of_two_mul_succ_le hξη
    rw [codeWellOrderSeq_moves_apply] at hc; split_ifs at hc
    · simp only [frontInnerCell_coord_x, ExtCoord.inner.injEq] at hc
      exact hx (η / 2) hlt
        ((Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp ((codeWellOrderSeq_len p k r) ▸ hη)) hc
    · simp only [frontInnerCell_coord_y, ExtCoord.inner.injEq] at hc
      exact hlt.ne (congr_arg Subtype.val (Ordinal.enum_inj.mp (Layer.pos_injective hc)))]
  rw [← two_mul_add_one_add_one ξ,
    BasicSeq.trace_add_one_of_lt _ _ (two_mul_add_one_lt_codeWellOrderSeq_len p k r hξ),
    codeWellOrderSeq_moves_odd p k r hξ, permAct_quarterTurn_one_apply .y _ _ (by simp),
    rotCell_y_inv_frontInnerCell]
  exact trace_codeWellOrderSeq_left_pos_eq_orange p k r hξ rfl
    (Cell.ofFacePlane_coord_next Face.left (.pos (Ordinal.enum r ⟨ξ, hξ⟩)) x)

private theorem codeWellOrderConfig_front_eq_blue_of_enum (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] {ξ : Ordinal.{u}}
    (hξ : ξ < Ordinal.type r) {y : Layer p L}
    (hy : ∀ ν, ξ ≤ ν → ∀ hν : ν < Ordinal.type r, y ≠ .pos (Ordinal.enum r ⟨ν, hν⟩)) :
    codeWellOrderConfig p k r
      (frontInnerCell p k (.pos (Ordinal.enum r ⟨ξ, hξ⟩)) y) = some .blue := by
  rw [codeWellOrderConfig_def, BasicSeq.act_def]
  rw [trace_eq_of_forall_Ico _ _ _ (two_mul_add_one_lt_codeWellOrderSeq_len p k r hξ).le
    fun η hξη _ hη hc => by
      rw [codeWellOrderSeq_moves_apply] at hc; split_ifs at hc with hmod
      · simp only [frontInnerCell_coord_x, ExtCoord.inner.injEq] at hc
        exact (lt_div_two_of_two_mul_add_one_le_of_mod_zero hξη hmod).ne
          (congr_arg Subtype.val (Ordinal.enum_inj.mp (Layer.pos_injective hc)))
      · simp only [frontInnerCell_coord_y, ExtCoord.inner.injEq] at hc
        exact hy (η / 2) (le_div_two_of_two_mul_add_one_le hξη)
          ((Ordinal.lt_mul_iff_div_lt two_ne_zero_ord).mp ((codeWellOrderSeq_len p k r) ▸ hη)) hc]
  rw [BasicSeq.trace_add_one_of_lt _ _ (two_mul_lt_codeWellOrderSeq_len p k r hξ),
    codeWellOrderSeq_moves_even p k r hξ, permAct_quarterTurn_one_apply .x _ _ (by simp),
    rotCell_x_inv_frontInnerCell]
  exact trace_codeWellOrderSeq_up_pos_eq_blue p k r hξ rfl
    (Cell.ofFacePlane_coord_prev Face.up (-y) (.pos (Ordinal.enum r ⟨ξ, hξ⟩)))

/-! ### Exact Front-face color characterization -/

/-- Lower-left / non-positive quadrant: if neither `x` nor `y` is strictly positive, the
Front-face cell `(x, y)` is unaffected by `codeWellOrderSeq p k r` and retains color `.white`. -/
theorem codeWellOrderConfig_frontInnerCell_of_not_isPos_of_not_isPos (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] {x y : Layer p L}
    (hx : ¬ x.IsPos) (hy : ¬ y.IsPos) :
    codeWellOrderConfig p k r (frontInnerCell p k x y) = some .white := by
  rw [codeWellOrderConfig_def, BasicSeq.act_def]
  rw [trace_eq_of_forall_Ico _ _ _ zero_le fun η _ _ _ hc => by
    rw [codeWellOrderSeq_moves_apply] at hc; split_ifs at hc
    · simp only [frontInnerCell_coord_x, ExtCoord.inner.injEq] at hc; exact hx (hc ▸ by simp)
    · simp only [frontInnerCell_coord_y, ExtCoord.inner.injEq] at hc; exact hy (hc ▸ by simp)]
  rw [BasicSeq.trace_zero, fSolved_apply, frontInnerCell_face, faceColor_front]

/-- Upper-left quadrant: if `¬ x.IsPos`, then `(x, +β)` on `Face.front` has color `.orange`. -/
theorem codeWellOrderConfig_frontInnerCell_of_not_isPos_pos (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] {x : Layer p L} (hx : ¬ x.IsPos) (β : L) :
    codeWellOrderConfig p k r (frontInnerCell p k x (.pos β)) = some .orange := by
  have h := codeWellOrderConfig_front_eq_orange_of_enum p k r (x := x)
    (Ordinal.typein_lt_type r β) fun _ _ _ hc => hx (hc ▸ by simp)
  rwa [Ordinal.enum_typein] at h

/-- Lower-right quadrant: if `¬ y.IsPos`, then `(+α, y)` on `Face.front` has color `.blue`. -/
theorem codeWellOrderConfig_frontInnerCell_pos_of_not_isPos (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] (α : L) {y : Layer p L} (hy : ¬ y.IsPos) :
    codeWellOrderConfig p k r (frontInnerCell p k (.pos α) y) = some .blue := by
  have h := codeWellOrderConfig_front_eq_blue_of_enum p k r (y := y)
    (Ordinal.typein_lt_type r α) fun _ _ _ hc => hy (hc ▸ by simp)
  rwa [Ordinal.enum_typein] at h

/-- Upper-right diagonal: every cell `(+α, +α)` on `Face.front` has color `.orange` because
$T_{y,+\alpha}$ immediately follows $T_{x,+\alpha}$. -/
@[simp] theorem codeWellOrderConfig_frontInnerCell_diag (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] (α : L) :
    codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos α)) = some .orange := by
  have h := codeWellOrderConfig_front_eq_orange_of_enum p k r (x := .pos α)
    (Ordinal.typein_lt_type r α) fun ν hlt hν hc =>
      hlt.ne ((congr_arg (Ordinal.typein r) (Layer.pos_injective hc)).trans
        (Ordinal.typein_enum r hν))
  rwa [Ordinal.enum_typein] at h

/-- Upper-right above-diagonal encoding: if `r α β`, then `(+α, +β)` on `Face.front` has color
`.orange`. -/
theorem codeWellOrderConfig_frontInnerCell_of_rel (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {α β : L} (hαβ : r α β) :
    codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos β)) = some .orange := by
  have h := codeWellOrderConfig_front_eq_orange_of_enum p k r (x := .pos α)
    (Ordinal.typein_lt_type r β) fun ν hlt hν hc =>
      (((Ordinal.typein_lt_typein r).mpr hαβ).trans hlt).ne
        ((congr_arg (Ordinal.typein r) (Layer.pos_injective hc)).trans (Ordinal.typein_enum r hν))
  rwa [Ordinal.enum_typein] at h

/-- Upper-right below-diagonal encoding: if `r α β`, then `(+β, +α)` on `Face.front` has color
`.blue`. -/
theorem codeWellOrderConfig_frontInnerCell_swap_of_rel (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {α β : L} (hαβ : r α β) :
    codeWellOrderConfig p k r (frontInnerCell p k (.pos β) (.pos α)) = some .blue := by
  have h := codeWellOrderConfig_front_eq_blue_of_enum p k r (y := .pos α)
    (Ordinal.typein_lt_type r β) fun ν hle hν hc =>
      (((Ordinal.typein_lt_typein r).mpr hαβ).trans_le hle).ne
        ((congr_arg (Ordinal.typein r) (Layer.pos_injective hc)).trans (Ordinal.typein_enum r hν))
  rwa [Ordinal.enum_typein] at h

/-- For any two distinct elements `α ≠ β`, one of the dual Front-face cells `(+α, +β)` and
`(+β, +α)` is `.orange` and the other is `.blue`. -/
theorem codeWellOrderConfig_frontInnerCell_dual_colors (p : Parity) (k : CubeKind) {L : Type u}
    (r : L → L → Prop) [IsWellOrder L r] {α β : L} (hne : α ≠ β) :
    (codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos β)) = some .orange ∧
        codeWellOrderConfig p k r (frontInnerCell p k (.pos β) (.pos α)) = some .blue) ∨
      (codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos β)) = some .blue ∧
        codeWellOrderConfig p k r (frontInnerCell p k (.pos β) (.pos α)) = some .orange) := by
  rcases trichotomous_of r α β with hαβ | rfl | hβα
  · exact Or.inl ⟨codeWellOrderConfig_frontInnerCell_of_rel p k r hαβ,
      codeWellOrderConfig_frontInnerCell_swap_of_rel p k r hαβ⟩
  · exact absurd rfl hne
  · exact Or.inr ⟨codeWellOrderConfig_frontInnerCell_swap_of_rel p k r hβα,
      codeWellOrderConfig_frontInnerCell_of_rel p k r hβα⟩

/-- Exact decoding of the strict well-order `r` from the upper-right quadrant of `Face.front`:
`r α β` holds iff `α ≠ β` and `(+α, +β)` has color `.orange`. -/
theorem rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] (α β : L) :
    r α β ↔ α ≠ β ∧
      codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos β)) = some .orange := by
  refine ⟨fun hαβ => ⟨fun h => irrefl_of r α (h ▸ hαβ),
    codeWellOrderConfig_frontInnerCell_of_rel p k r hαβ⟩, fun ⟨hne, horange⟩ => ?_⟩
  rcases trichotomous_of r α β with hαβ | rfl | hβα
  · exact hαβ
  · exact absurd rfl hne
  · have hblue := codeWellOrderConfig_frontInnerCell_swap_of_rel p k r hβα
    rw [horange] at hblue; exact absurd (Option.some.inj hblue) (by decide)

/-- Exact decoding of the reflexive well-order `α ≼ β` (`r α β ∨ α = β`) from `Face.front`:
`r α β ∨ α = β` holds iff `(+α, +β)` has color `.orange`. -/
theorem rel_or_eq_iff_codeWellOrderConfig_frontInnerCell_eq_orange (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] (α β : L) :
    (r α β ∨ α = β) ↔
      codeWellOrderConfig p k r (frontInnerCell p k (.pos α) (.pos β)) = some .orange := by
  rcases eq_or_ne α β with rfl | hne
  · simp
  · simp [hne, rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange p k r α β]

/-- Dual decoding of `r` via `.blue` below the diagonal: `r α β` holds iff `(+β, +α)` has color
`.blue`. -/
theorem rel_iff_codeWellOrderConfig_frontInnerCell_swap_eq_blue (p : Parity) (k : CubeKind)
    {L : Type u} (r : L → L → Prop) [IsWellOrder L r] (α β : L) :
    r α β ↔ codeWellOrderConfig p k r (frontInnerCell p k (.pos β) (.pos α)) = some .blue := by
  refine ⟨codeWellOrderConfig_frontInnerCell_swap_of_rel p k r, fun hblue => ?_⟩
  rcases trichotomous_of r α β with hαβ | rfl | hβα
  · exact hαβ
  · rw [codeWellOrderConfig_frontInnerCell_diag] at hblue
    exact absurd (Option.some.inj hblue) (by decide)
  · rw [codeWellOrderConfig_frontInnerCell_of_rel p k r hβα] at hblue
    exact absurd (Option.some.inj hblue) (by decide)

/-! ### Injectivity on well-orders and ordinal embedding from `[#L, (#L)⁺)` -/

/-- Distinct strict well-orders on `L` produce distinct configurations `codeWellOrderConfig p k r`.
-/
theorem codeWellOrderConfig_injective (p : Parity) (k : CubeKind) {L : Type u}
    {r₁ r₂ : L → L → Prop} [IsWellOrder L r₁] [IsWellOrder L r₂]
    (h : codeWellOrderConfig p k r₁ = codeWellOrderConfig p k r₂) : r₁ = r₂ := by
  funext α β; apply propext
  rw [rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange p k r₁ α β,
    rel_iff_codeWellOrderConfig_frontInnerCell_eq_orange p k r₂ α β, h]

private noncomputable def equivToTypeOfMemOrdIco {L : Type u}
    {θ : Ordinal.{u}} (hlo : (#L).ord ≤ θ) (hhi : θ < (Order.succ (#L)).ord) : L ≃ θ.ToType := by
  have hcard : θ.card = #L := le_antisymm (Ordinal.card_le_iff.mpr hhi) (Cardinal.ord_le.mp hlo)
  exact Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_toType, hcard]))

private def relOfEquivToType {L : Type u} {θ : Ordinal.{u}} (e : L ≃ θ.ToType) : L → L → Prop :=
  fun a b => e a < e b

private theorem isWellOrder_relOfEquivToType {L : Type u} {θ : Ordinal.{u}} (e : L ≃ θ.ToType) :
    IsWellOrder L (relOfEquivToType e) :=
  RelIso.IsWellOrder.preimage (· < · : θ.ToType → θ.ToType → Prop) e

private theorem type_relOfEquivToType {L : Type u} {θ : Ordinal.{u}} (e : L ≃ θ.ToType) :
    @Ordinal.type L (relOfEquivToType e) (isWellOrder_relOfEquivToType e) = θ := by
  let iso : @RelIso L θ.ToType (relOfEquivToType e) (· < ·) := ⟨e, Iff.rfl⟩
  let _ : IsWellOrder L (relOfEquivToType e) := isWellOrder_relOfEquivToType e
  exact iso.ordinalType_congr.trans (Ordinal.type_toType θ)

private theorem ordinal_type_congr_eq {α : Type u} {r₁ r₂ : α → α → Prop}
    (wo₁ : IsWellOrder α r₁) (wo₂ : IsWellOrder α r₂) (h : r₁ = r₂) :
    @Ordinal.type α r₁ wo₁ = @Ordinal.type α r₂ wo₂ := by
  subst h; exact congr_arg (@Ordinal.type α r₁) (Subsingleton.elim wo₁ wo₂)

/-- Explicit injection from the ordinal interval `[#L, (#L)⁺)` into legal accessible
configurations of `Cell p k L`. -/
noncomputable def wellOrderOrdinalEmbedding (p : Parity) (k : CubeKind) (L : Type u) :
    {θ : Ordinal.{u} // (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord} ↪
      {f : Config p k L // IsAccessible f ∧ f.IsLegal} where
  toFun θ :=
    let e := equivToTypeOfMemOrdIco θ.2.1 θ.2.2
    let _ : IsWellOrder L (relOfEquivToType e) := isWellOrder_relOfEquivToType e
    ⟨codeWellOrderConfig p k (relOfEquivToType e),
      isAccessible_codeWellOrderConfig p k (relOfEquivToType e),
      isLegal_codeWellOrderConfig p k (relOfEquivToType e)⟩
  inj' θ₁ θ₂ h := by
    let e₁ := equivToTypeOfMemOrdIco θ₁.2.1 θ₁.2.2
    let e₂ := equivToTypeOfMemOrdIco θ₂.2.1 θ₂.2.2
    let wo₁ : IsWellOrder L (relOfEquivToType e₁) := isWellOrder_relOfEquivToType e₁
    let wo₂ : IsWellOrder L (relOfEquivToType e₂) := isWellOrder_relOfEquivToType e₂
    have hrel : relOfEquivToType e₁ = relOfEquivToType e₂ :=
      @codeWellOrderConfig_injective p k L _ _ wo₁ wo₂ (congr_arg Subtype.val h)
    ext
    exact (type_relOfEquivToType e₁).symm.trans
      ((ordinal_type_congr_eq wo₁ wo₂ hrel).trans (type_relOfEquivToType e₂))

/-- Explicit injection from the ordinal interval `[#L, (#L)⁺)` into legal accessible
configurations of the odd edged infinitary Rubik's cube $\bar{\mathcal{Q}}_L$ (`EdgedCube L`). -/
noncomputable def edgedWellOrderOrdinalEmbedding (L : Type u) :
    {θ : Ordinal.{u} // (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord} ↪
      {f : Config .odd .edged L // IsAccessible f ∧ f.IsLegal} :=
  wellOrderOrdinalEmbedding .odd .edged L

/-- Explicit injection from the ordinal interval `[#L, (#L)⁺)` into legal accessible
configurations of the odd edgeless infinitary Rubik's cube $\mathcal{Q}_L$ (`EdgelessCube L`). -/
noncomputable def edgelessWellOrderOrdinalEmbedding (L : Type u) :
    {θ : Ordinal.{u} // (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord} ↪
      {f : Config .odd .edgeless L // IsAccessible f ∧ f.IsLegal} :=
  wellOrderOrdinalEmbedding .odd .edgeless L

/-- Explicit injection from the ordinal interval `[#L, (#L)⁺)` into legal accessible
configurations of `EvenEdgedCube L`. -/
noncomputable def evenEdgedWellOrderOrdinalEmbedding (L : Type u) :
    {θ : Ordinal.{u} // (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord} ↪
      {f : Config .even .edged L // IsAccessible f ∧ f.IsLegal} :=
  wellOrderOrdinalEmbedding .even .edged L

/-- Explicit injection from the ordinal interval `[#L, (#L)⁺)` into legal accessible
configurations of `EvenEdgelessCube L`. -/
noncomputable def evenEdgelessWellOrderOrdinalEmbedding (L : Type u) :
    {θ : Ordinal.{u} // (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord} ↪
      {f : Config .even .edgeless L // IsAccessible f ∧ f.IsLegal} :=
  wellOrderOrdinalEmbedding .even .edgeless L

/-- For infinite `L`, there are at least `(#L)⁺` legal accessible configurations on `Cell p k L`.
-/
theorem succ_card_le_card_legal_accessible (p : Parity) (k : CubeKind) (L : Type u)
    [Infinite L] :
    Order.succ (#L) ≤ #{f : Config p k L // IsAccessible f ∧ f.IsLegal} := by
  let A : Set Ordinal.{u} := Set.Iio (#L).ord
  let S : Set Ordinal.{u} := {θ : Ordinal.{u} | (#L).ord ≤ θ ∧ θ < (Order.succ (#L)).ord}
  let B : Set Ordinal.{u} := Set.Iio (Order.succ (#L)).ord
  have hdisj : Disjoint A S := Set.disjoint_left.mpr fun _ hA hS => not_le_of_gt hA hS.1
  have hunion : A ∪ S = B := by
    ext θ; simp only [Set.mem_union, Set.mem_Iio, Set.mem_ofPred_eq, A, S, B]
    refine ⟨fun h => h.elim (fun hlt => Cardinal.lt_ord.mpr
      ((Cardinal.lt_ord.mp hlt).trans (Order.lt_succ (#L)))) And.right, fun hB => ?_⟩
    rcases lt_or_ge θ (#L).ord with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨hge, hB⟩
  have hA : #A = Cardinal.lift.{u + 1} (#L) := by
    simp [A, Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  have hB : #B = Cardinal.lift.{u + 1} (Order.succ (#L)) := by
    simp [B, Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  have hinfA : ℵ₀ ≤ #A := by simp [hA, Cardinal.aleph0_le_mk L]
  have hmax : max #A #S = #B := by
    rw [← Cardinal.add_eq_max hinfA, ← Cardinal.mk_union_of_disjoint hdisj, hunion]
  have hltAB : #A < #B := by
    rw [hA, hB, Cardinal.lift_lt]; exact Order.lt_succ (#L)
  have hS : #S = Cardinal.lift.{u + 1} (Order.succ (#L)) := by
    rcases max_choice #A #S with hm | hm
    · exact absurd (hm.symm.trans hmax) hltAB.ne
    · rw [← hB, ← hmax, hm]
  have hle : Cardinal.lift.{u} #S ≤
      Cardinal.lift.{u + 1} #{f : Config p k L // IsAccessible f ∧ f.IsLegal} :=
    Cardinal.lift_mk_le'.mpr ⟨wellOrderOrdinalEmbedding p k L⟩
  rwa [hS, Cardinal.lift_lift, Cardinal.lift_le] at hle

end Papers.arxiv_2502_01650
