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

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2502_01650.Defs

/-!
# Infinitary Rubik's Cubes: Transfinite Traces, Convergence, Accessibility, and Cube Groups

Ordinal limit traces and actions of transfinite basic twist sequences, convergence and
twist-finiteness predicates, accessibility, solvability, God's number, the action-equivalence
quotient monoid $\mathbf{m}_L / {\sim}$, and the finite Rubik's cube group
$G_L = \mathbf{m}_L^{<\omega} / {\sim}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01650.limitCellVal`, `Papers.arxiv_2502_01650.BasicSeq.trace`,
  `Papers.arxiv_2502_01650.BasicSeq.act`: ordinal limit cell evaluation, transfinite labelling
  traces, and terminal configurations.
* `Papers.arxiv_2502_01650.BasicSeq.IsConvergentOver`,
  `Papers.arxiv_2502_01650.BasicSeq.IsUniversallyConvergent`,
  `Papers.arxiv_2502_01650.BasicSeq.IsTwistFinite`: convergence over a labelling, universal
  convergence, and twist-finiteness.
* `Papers.arxiv_2502_01650.IsAccessibleIn`, `Papers.arxiv_2502_01650.IsAccessibleFrom`,
  `Papers.arxiv_2502_01650.IsAccessible`, `Papers.arxiv_2502_01650.shortestSolveLen`,
  `Papers.arxiv_2502_01650.godsNumber`: accessibility, solvability, shortest solve lengths, and
  God's number.
* `Papers.arxiv_2502_01650.SameAction`, `Papers.arxiv_2502_01650.CubeMonoidQuot`,
  `Papers.arxiv_2502_01650.FinCubeGroup`: same-action congruence $\sim$, the quotient monoid
  $\mathbf{m}_L / {\sim}$, and the finite cube group $G_L = \mathbf{m}_L^{<\omega} / {\sim}$.

## Source correspondence

* `sec:definitions` (`arXiv:2502.01650v1`, Section 2, lines 124–148): transfinite traces and
  limits, labellings, universal convergence, $\mathbf{m}_L / {\sim}$, $G_L$, twist-finiteness, and
  accessibility.
* `cor:edged_GN` and `cor:GN_edgeless` (`arXiv:2502.01650v1`, lines 302–305, 692–695): shortest
  solve lengths and God's number.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01650

universe u v

private theorem ord_add_lt_add_left (a b c : Ordinal.{u}) :
    a + b < a + c ↔ b < c :=
  (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt

private theorem ord_add_le_add_left (a b c : Ordinal.{u}) :
    a + b ≤ a + c ↔ b ≤ c :=
  (Ordinal.isNormal_add_right a).strictMono.le_iff_le

private theorem ord_lt_add_one (a : Ordinal.{u}) : a < a + 1 := by
  have h := (ord_add_lt_add_left a 0 1).mpr zero_lt_one
  rwa [add_zero] at h

private theorem ord_lt_of_add_one_le {a b : Ordinal.{u}} (h : a + 1 ≤ b) : a < b :=
  (ord_lt_add_one a).trans_le h

/-- Limit-stage value of a cell along an ordinal history `prev`: equals `some x` iff `prev`
eventually stabilizes on `some x` strictly before `o`, and `none` ($\varnothing$) otherwise. -/
noncomputable def limitCellVal {X : Type v} (o : Ordinal.{u})
    (prev : ∀ ξ < o, Option X) : Option X := by
  classical
  exact if h : ∃ x : X, ∃ α < o, ∀ ξ (hξ : ξ < o), α ≤ ξ → prev ξ hξ = some x
    then some h.choose else none

@[simp] theorem limitCellVal_eq_some_iff {X : Type v} (o : Ordinal.{u})
    (prev : ∀ ξ < o, Option X) (x : X) :
    limitCellVal o prev = some x ↔
      ∃ α < o, ∀ ξ (hξ : ξ < o), α ≤ ξ → prev ξ hξ = some x := by
  classical
  unfold limitCellVal
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · rintro ⟨α, hα, hprev⟩
      obtain ⟨α', hα', hprev'⟩ := h.choose_spec
      have hm : max α α' < o := max_lt hα hα'
      have e₁ := hprev (max α α') hm (le_max_left α α')
      have e₂ := hprev' (max α α') hm (le_max_right α α')
      exact Option.some.inj (e₂.symm.trans e₁)
  · simp only [false_iff]
    exact fun hx => h ⟨x, hx⟩

@[simp] theorem limitCellVal_eq_none_iff {X : Type v} (o : Ordinal.{u})
    (prev : ∀ ξ < o, Option X) :
    limitCellVal o prev = none ↔
      ∀ (x : X), ∀ α < o, ∃ ξ, ∃ hξ : ξ < o, α ≤ ξ ∧ prev ξ hξ ≠ some x := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, limitCellVal_eq_some_iff, not_exists, not_and, not_forall]
  constructor
  · intro h x α hα
    obtain ⟨ξ, hξ, hαξ, hne⟩ := h x α hα
    exact ⟨ξ, hξ, hαξ, hne⟩
  · intro h x α hα
    obtain ⟨ξ, hξ, hαξ, hne⟩ := h x α hα
    exact ⟨ξ, hξ, hαξ, hne⟩

namespace BasicSeq

/-- Transfinite sequence of labellings $\langle f_\eta : \eta \le \theta \rangle$ generated by
applying `s` to initial labelling `f₀` (extending constantly for $\eta > s.\mathrm{len}$). -/
noncomputable def trace {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) (o : Ordinal.{u}) : Labelling p k L X :=
  Ordinal.limitRecOn o
    f₀
    (fun η fη => if h : η < s.len then permAct (s.moves ⟨η, h⟩).toPerm fη else fη)
    (fun l _ prev => fun c => limitCellVal l (fun ξ hξ => prev ξ hξ c))

@[simp] theorem trace_zero {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) :
    s.trace f₀ 0 = f₀ := by
  simp [trace]

@[simp] theorem trace_add_one_of_lt {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) {η : Ordinal.{u}} (hη : η < s.len) :
    s.trace f₀ (η + 1) = permAct (s.moves ⟨η, hη⟩).toPerm (s.trace f₀ η) := by
  unfold trace
  rw [Ordinal.limitRecOn_add_one]
  split_ifs
  rfl

theorem trace_add_one_of_ge {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) {η : Ordinal.{u}} (hη : s.len ≤ η) :
    s.trace f₀ (η + 1) = s.trace f₀ η := by
  have hnot : ¬ (η < s.len) := not_lt_of_ge hη
  unfold trace
  rw [Ordinal.limitRecOn_add_one]
  split_ifs
  rfl

theorem trace_limit {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (c : Cell p k L) :
    s.trace f₀ l c = limitCellVal l (fun ξ _ => s.trace f₀ ξ c) := by
  simp [trace, Ordinal.limitRecOn_limit _ _ _ _ hl]

/-- Terminal labelling $(\vec{\sigma} f_0) = f_\theta$ at stage $\theta = s.\mathrm{len}$. -/
noncomputable def act {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) : Labelling p k L X :=
  s.trace f₀ s.len

theorem act_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) :
    s.act f₀ = s.trace f₀ s.len := by rfl

@[simp] theorem act_empty {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f₀ : Labelling p k L X) : (empty : BasicSeq p k L).act f₀ = f₀ := by
  simp [act]

@[simp] theorem act_one {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f₀ : Labelling p k L X) : (1 : BasicSeq p k L).act f₀ = f₀ :=
  act_empty f₀

@[simp] theorem act_singleton {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (t : BasicTwist p k L) (f₀ : Labelling p k L X) :
    (singleton t).act f₀ = permAct t.toPerm f₀ := by
  have h1 : (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
  rw [act, singleton_len, h1, trace_add_one_of_lt _ _ (by simp), trace_zero, singleton_moves]

theorem trace_congr_prefix {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    {s₁ s₂ : BasicSeq p k L} (f₀ : Labelling p k L X) {θ : Ordinal.{u}}
    (h₁ : θ ≤ s₁.len) (h₂ : θ ≤ s₂.len)
    (hm : ∀ η (hη : η < θ),
      s₁.moves ⟨η, hη.trans_le h₁⟩ = s₂.moves ⟨η, hη.trans_le h₂⟩) :
    ∀ η ≤ θ, s₁.trace f₀ η = s₂.trace f₀ η := by
  intro η
  refine Ordinal.limitRecOn η ?_ ?_ ?_
  · intro _; simp
  · intro ζ ih hζ1
    have hζ : ζ < θ := ord_lt_of_add_one_le hζ1
    rw [trace_add_one_of_lt _ _ (hζ.trans_le h₁), trace_add_one_of_lt _ _ (hζ.trans_le h₂),
      hm ζ hζ, ih hζ.le]
  · intro l hl ih hlθ
    ext c : 1
    apply Option.ext; intro x
    rw [trace_limit _ _ hl, trace_limit _ _ hl, limitCellVal_eq_some_iff,
      limitCellVal_eq_some_iff]
    exact exists_congr fun α => and_congr_right fun _ =>
      forall_congr' fun ξ => forall_congr' fun hξ =>
        imp_congr_right fun _ => by rw [ih ξ hξ (hξ.le.trans hlθ)]

@[simp] theorem trace_take {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) {θ : Ordinal.{u}} (hθ : θ ≤ s.len)
    {η : Ordinal.{u}} (hη : η ≤ θ) :
    (s.take θ hθ).trace f₀ η = s.trace f₀ η :=
  trace_congr_prefix (s₁ := s.take θ hθ) (s₂ := s) f₀ le_rfl hθ (fun _ _ => rfl) η hη

@[simp] theorem act_take {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) {θ : Ordinal.{u}} (hθ : θ ≤ s.len) :
    (s.take θ hθ).act f₀ = s.trace f₀ θ :=
  trace_take s f₀ hθ le_rfl

theorem trace_concat_left {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s t : BasicSeq p k L) (f₀ : Labelling p k L X) {η : Ordinal.{u}} (hη : η ≤ s.len) :
    (s.concat t).trace f₀ η = s.trace f₀ η :=
  trace_congr_prefix (s₁ := s.concat t) (s₂ := s) f₀ le_self_add le_rfl
    (fun _ h => concat_moves_left s t h) η hη

private theorem isSuccLimit_add {a l : Ordinal.{u}} (hl : Order.IsSuccLimit l) :
    Order.IsSuccLimit (a + l) := by
  have hpos : a < a + l := by simpa using (ord_add_lt_add_left a 0 l).mpr hl.bot_lt
  refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
  have hb1 : b < b + 1 := ord_lt_add_one b
  rcases lt_or_ge b a with hba | hab
  · have hle : b + 1 ≤ a := by rwa [← Order.succ_eq_add_one, Order.succ_le_iff]
    exact hb.2 hb1 (hle.trans_lt hpos)
  · obtain ⟨ξ, rfl⟩ : ∃ ξ, b = a + ξ := ⟨b - a, (Ordinal.add_sub_cancel_of_le hab).symm⟩
    have hξl : ξ < l := (ord_add_lt_add_left a ξ l).mp hb.lt
    have hξ1 : ξ + 1 < l := by
      rw [← Order.succ_eq_add_one]
      exact hl.succ_lt hξl
    have hb1_lt : a + ξ + 1 < a + l := by
      rw [add_assoc]
      exact (ord_add_lt_add_left a (ξ + 1) l).mpr hξ1
    exact hb.2 hb1 hb1_lt

theorem trace_concat_right {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s t : BasicSeq p k L) (f₀ : Labelling p k L X) {η : Ordinal.{u}} (hη : η ≤ t.len) :
    (s.concat t).trace f₀ (s.len + η) = t.trace (s.act f₀) η := by
  revert hη
  refine Ordinal.limitRecOn η ?_ ?_ ?_
  · intro _
    rw [add_zero, trace_concat_left s t f₀ le_rfl, act, trace_zero]
  · intro ζ ih hζ1
    have hζ : ζ < t.len := ord_lt_of_add_one_le hζ1
    have hadd : s.len + (ζ + 1) = (s.len + ζ) + 1 := (add_assoc s.len ζ 1).symm
    rw [hadd, trace_add_one_of_lt _ _ ((ord_add_lt_add_left s.len ζ t.len).mpr hζ),
      concat_moves_right s t hζ, ih hζ.le, trace_add_one_of_lt _ _ hζ]
  · intro l hl ih hlt
    have hsl : Order.IsSuccLimit (s.len + l) := isSuccLimit_add hl
    ext c : 1
    apply Option.ext; intro x
    rw [trace_limit _ _ hsl, trace_limit _ _ hl, limitCellVal_eq_some_iff,
      limitCellVal_eq_some_iff]
    constructor
    · rintro ⟨β, hβ, hprev⟩
      obtain ⟨α, hαl, hβα⟩ := (Ordinal.lt_add_iff_of_isSuccLimit hl).mp hβ
      refine ⟨α, hαl, fun ξ hξl hαξ => ?_⟩
      rw [← ih ξ hξl (hξl.le.trans hlt)]
      exact hprev (s.len + ξ) ((ord_add_lt_add_left s.len ξ l).mpr hξl)
        (hβα.le.trans ((ord_add_le_add_left s.len α ξ).mpr hαξ))
    · rintro ⟨α, hα, hprev⟩
      refine ⟨s.len + α, (ord_add_lt_add_left s.len α l).mpr hα, fun ν hν hle => ?_⟩
      have hsν : s.len ≤ ν := le_self_add.trans hle
      obtain ⟨ξ, rfl⟩ : ∃ ξ, ν = s.len + ξ :=
        ⟨ν - s.len, (Ordinal.add_sub_cancel_of_le hsν).symm⟩
      have hξl : ξ < l := (ord_add_lt_add_left s.len ξ l).mp hν
      have hαξ : α ≤ ξ := (ord_add_le_add_left s.len α ξ).mp hle
      rw [ih ξ hξl (hξl.le.trans hlt)]
      exact hprev ξ hξl hαξ

@[simp] theorem act_concat {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s t : BasicSeq p k L) (f₀ : Labelling p k L X) :
    (s.concat t).act f₀ = t.act (s.act f₀) := by
  rw [act_def, concat_len, trace_concat_right s t f₀ le_rfl, ← act_def]

@[simp] theorem act_mul {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (τ σ : BasicSeq p k L) (f₀ : Labelling p k L X) :
    (τ * σ).act f₀ = τ.act (σ.act f₀) :=
  act_concat σ τ f₀

theorem act_ofList_cons {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (t : BasicTwist p k L) (ts : List (BasicTwist p k L)) (f₀ : Labelling p k L X) :
    (ofList (t :: ts)).act f₀ = (ofList ts).act (permAct t.toPerm f₀) := by
  rw [ofList_cons, act_concat, act_singleton]

/-! ### 4. Convergence, Twist-Finiteness, Accessibility, and God's Number -/

/-- A basic sequence `s` is *convergent over* a labelling `f₀` if the terminal labelling `s.act f₀`
is legal. -/
def IsConvergentOver {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) : Prop :=
  (s.act f₀).IsLegal

theorem isConvergentOver_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (s : BasicSeq p k L) (f₀ : Labelling p k L X) :
    s.IsConvergentOver f₀ ↔ (s.act f₀).IsLegal := by rfl

/-- A basic sequence `s` is *universally convergent* ($\vec{\sigma} \in \mathbf{uc}_L$) if it is
convergent over the canonical identity labelling `idLabelling`. -/
def IsUniversallyConvergent {p : Parity} {k : CubeKind} {L : Type u}
    (s : BasicSeq p k L) : Prop :=
  s.IsConvergentOver idLabelling

theorem isUniversallyConvergent_def {p : Parity} {k : CubeKind} {L : Type u}
    (s : BasicSeq p k L) : s.IsUniversallyConvergent ↔ (s.act idLabelling).IsLegal := by rfl

/-- A basic sequence `s` is *twist-finite* if each basic twist $t$ occurs at only finitely many
stages $\eta < s.\mathrm{len}$. -/
def IsTwistFinite {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L) : Prop :=
  ∀ t : BasicTwist p k L, {i : Set.Iio s.len | s.moves i = t}.Finite

theorem isTwistFinite_def {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L) :
    s.IsTwistFinite ↔ ∀ t : BasicTwist p k L, {i : Set.Iio s.len | s.moves i = t}.Finite := by
  rfl

@[simp] theorem isUniversallyConvergent_empty {p : Parity} {k : CubeKind} {L : Type u} :
    (empty : BasicSeq p k L).IsUniversallyConvergent := by
  simp [IsUniversallyConvergent, IsConvergentOver]

@[simp] theorem isTwistFinite_empty {p : Parity} {k : CubeKind} {L : Type u} :
    (empty : BasicSeq p k L).IsTwistFinite := by
  intro t
  refine Set.Subsingleton.finite fun ⟨η, hη⟩ _ =>
    (not_lt_of_ge zero_le (show η < 0 from hη)).elim

@[simp] theorem isTwistFinite_singleton {p : Parity} {k : CubeKind} {L : Type u}
    (t₀ : BasicTwist p k L) : (singleton t₀).IsTwistFinite := by
  have lt_one : ∀ η : Ordinal.{u}, η < 1 → η = 0 := by
    intro η h
    by_contra h0
    have hpos : 0 < η := lt_of_le_of_ne zero_le (Ne.symm h0)
    have hle : 1 ≤ η := by
      have hs := (Order.succ_le_iff).mpr hpos
      rwa [Order.succ_eq_add_one, zero_add] at hs
    exact not_lt_of_ge hle h
  intro t
  refine Set.Subsingleton.finite fun ⟨η₁, h₁⟩ _ ⟨η₂, h₂⟩ _ => ?_
  exact Subtype.ext ((lt_one η₁ h₁).trans (lt_one η₂ h₂).symm)

theorem IsTwistFinite.concat {p : Parity} {k : CubeKind} {L : Type u}
    {s₁ s₂ : BasicSeq p k L} (h₁ : s₁.IsTwistFinite) (h₂ : s₂.IsTwistFinite) :
    (s₁.concat s₂).IsTwistFinite := by
  intro t
  let f₁ : {i : Set.Iio s₁.len | s₁.moves i = t} →
      Set.Iio (s₁.concat s₂).len :=
    fun ⟨⟨η, hη⟩, _⟩ => ⟨η, Set.mem_Iio.mpr <| by
      rw [concat_len]; exact (Set.mem_Iio.mp hη).trans_le le_self_add⟩
  let f₂ : {j : Set.Iio s₂.len | s₂.moves j = t} →
      Set.Iio (s₁.concat s₂).len :=
    fun ⟨⟨ξ, hξ⟩, _⟩ => ⟨s₁.len + ξ, Set.mem_Iio.mpr <| by
      rw [concat_len]; exact (ord_add_lt_add_left s₁.len ξ s₂.len).mpr (Set.mem_Iio.mp hξ)⟩
  have hsub : {i : Set.Iio (s₁.concat s₂).len | (s₁.concat s₂).moves i = t} ⊆
      Set.range f₁ ∪ Set.range f₂ := by
    rintro ⟨η, hη⟩ hm
    by_cases hlt : η < s₁.len
    · refine Or.inl ⟨⟨⟨η, hlt⟩, ?_⟩, rfl⟩
      simpa [concat_moves_left s₁ s₂ hlt] using hm
    · have hle : s₁.len ≤ η := not_lt.mp hlt
      have hsub_lt : η - s₁.len < s₂.len :=
        (Ordinal.sub_lt_of_le hle).mpr (by simpa [concat_len] using Set.mem_Iio.mp hη)
      refine Or.inr ⟨⟨⟨η - s₁.len, hsub_lt⟩, ?_⟩, ?_⟩
      · have hsub_eq : (⟨s₁.len + (η - s₁.len), Set.mem_Iio.mpr <| by
            rw [concat_len]
            exact (Ordinal.isNormal_add_right s₁.len).strictMono.lt_iff_lt.mpr hsub_lt⟩ :
            Set.Iio (s₁.concat s₂).len) = ⟨η, hη⟩ := by
          apply Subtype.ext
          exact Ordinal.add_sub_cancel_of_le hle
        have heq : (s₁.concat s₂).moves ⟨s₁.len + (η - s₁.len), Set.mem_Iio.mpr <| by
            rw [concat_len]
            exact (Ordinal.isNormal_add_right s₁.len).strictMono.lt_iff_lt.mpr hsub_lt⟩ = t := by
          rw [hsub_eq]; exact hm
        simpa [concat_moves_right s₁ s₂ hsub_lt] using heq
      · apply Subtype.ext
        exact Ordinal.add_sub_cancel_of_le hle
  have : Finite {i : Set.Iio s₁.len | s₁.moves i = t} := h₁ t
  have : Finite {j : Set.Iio s₂.len | s₂.moves j = t} := h₂ t
  exact ((Set.finite_range f₁).union (Set.finite_range f₂)).subset hsub

theorem isTwistFinite_ofList {p : Parity} {k : CubeKind} {L : Type u}
    (l : List (BasicTwist p k L)) : (ofList l).IsTwistFinite := by
  induction l with
  | nil => rw [ofList_nil]; exact isTwistFinite_empty
  | cons t ts ih => rw [ofList_cons]; exact (isTwistFinite_singleton t).concat ih

theorem IsTwistFinite.take {p : Parity} {k : CubeKind} {L : Type u}
    {s : BasicSeq p k L} (hs : s.IsTwistFinite) (θ : Ordinal.{u}) (hθ : θ ≤ s.len) :
    (s.take θ hθ).IsTwistFinite := by
  intro t
  let emb : Set.Iio θ → Set.Iio s.len := fun ⟨η, hη⟩ => ⟨η, hη.trans_le hθ⟩
  have hinj : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (congrArg (fun x : Set.Iio s.len => x.1) h)
  exact (hs t).preimage hinj.injOn

end BasicSeq

/-- Configuration `f` is *accessible from* `f₀` in at most `θ` moves if some `s` with `s.len ≤ θ`
satisfies `s.act f₀ = f`. -/
def IsAccessibleIn {p : Parity} {k : CubeKind} {L : Type u}
    (f₀ f : Config p k L) (θ : Ordinal.{u}) : Prop :=
  ∃ s : BasicSeq p k L, s.len ≤ θ ∧ s.act f₀ = f

theorem isAccessibleIn_def {p : Parity} {k : CubeKind} {L : Type u}
    (f₀ f : Config p k L) (θ : Ordinal.{u}) :
    IsAccessibleIn f₀ f θ ↔ ∃ s : BasicSeq p k L, s.len ≤ θ ∧ s.act f₀ = f := by rfl

/-- Configuration `f` is *accessible from* `f₀` if `s.act f₀ = f` for some basic sequence `s`. -/
def IsAccessibleFrom {p : Parity} {k : CubeKind} {L : Type u}
    (f₀ f : Config p k L) : Prop :=
  ∃ s : BasicSeq p k L, s.act f₀ = f

theorem isAccessibleFrom_def {p : Parity} {k : CubeKind} {L : Type u}
    (f₀ f : Config p k L) :
    IsAccessibleFrom f₀ f ↔ ∃ s : BasicSeq p k L, s.act f₀ = f := by rfl

/-- Configuration `f` is *accessible* if it is accessible from $f_{\mathrm{solved}}$. -/
def IsAccessible {p : Parity} {k : CubeKind} {L : Type u} (f : Config p k L) : Prop :=
  IsAccessibleFrom fSolved f

theorem isAccessible_def {p : Parity} {k : CubeKind} {L : Type u} (f : Config p k L) :
    IsAccessible f ↔ IsAccessibleFrom fSolved f := by rfl

@[simp] theorem isAccessibleFrom_refl {p : Parity} {k : CubeKind} {L : Type u}
    (f : Config p k L) : IsAccessibleFrom f f :=
  ⟨BasicSeq.empty, BasicSeq.act_empty f⟩

theorem IsAccessibleFrom.trans {p : Parity} {k : CubeKind} {L : Type u}
    {f₀ f₁ f₂ : Config p k L} (h₁ : IsAccessibleFrom f₀ f₁) (h₂ : IsAccessibleFrom f₁ f₂) :
    IsAccessibleFrom f₀ f₂ := by
  obtain ⟨s₁, rfl⟩ := h₁; obtain ⟨s₂, rfl⟩ := h₂
  exact ⟨s₁.concat s₂, BasicSeq.act_concat s₁ s₂ f₀⟩

@[simp] theorem isAccessible_fSolved {p : Parity} {k : CubeKind} {L : Type u} :
    IsAccessible (fSolved : Config p k L) :=
  isAccessibleFrom_refl fSolved

/-- Configuration `f` is *solvable in* `θ` moves if `s.act f = fSolved` for some `s` of length
`θ`. -/
def IsSolvableIn {p : Parity} {k : CubeKind} {L : Type u}
    (f : Config p k L) (θ : Ordinal.{u}) : Prop :=
  ∃ s : BasicSeq p k L, s.len = θ ∧ s.act f = fSolved

/-- Configuration `f` is *solvable* if `fSolved` is accessible from `f`. -/
def IsSolvable {p : Parity} {k : CubeKind} {L : Type u} (f : Config p k L) : Prop :=
  IsAccessibleFrom f fSolved

/-- Ordinal length of the shortest solve from configuration `f` (`sInf` of all solve lengths). -/
noncomputable def shortestSolveLen {p : Parity} {k : CubeKind} {L : Type u}
    (f : Config p k L) : Ordinal.{u} :=
  sInf {θ : Ordinal.{u} | IsSolvableIn f θ}

theorem shortestSolveLen_def {p : Parity} {k : CubeKind} {L : Type u}
    (f : Config p k L) :
    shortestSolveLen f = sInf {θ : Ordinal.{u} | IsSolvableIn f θ} := by rfl

theorem isSolvableIn_shortestSolveLen {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} (hf : IsSolvable f) :
    IsSolvableIn f (shortestSolveLen f) := by
  obtain ⟨s, hs⟩ := hf
  exact csInf_mem (⟨s.len, s, rfl, hs⟩ : {θ : Ordinal.{u} | IsSolvableIn f θ}.Nonempty)

theorem shortestSolveLen_le {p : Parity} {k : CubeKind} {L : Type u}
    {f : Config p k L} {θ : Ordinal.{u}} (h : IsSolvableIn f θ) :
    shortestSolveLen f ≤ θ :=
  csInf_le (OrderBot.bddBelow _) h

@[simp] theorem shortestSolveLen_fSolved {p : Parity} {k : CubeKind} {L : Type u} :
    shortestSolveLen (fSolved : Config p k L) = 0 :=
  le_antisymm (shortestSolveLen_le ⟨BasicSeq.empty, BasicSeq.empty_len,
    BasicSeq.act_empty fSolved⟩) zero_le

/-- God's number for `Cell p k L`: the supremum over all legal accessible configurations `f` of the
length of the shortest solve from `f`. -/
noncomputable def godsNumber (p : Parity) (k : CubeKind) (L : Type u) : Ordinal.{u} :=
  sSup (shortestSolveLen '' {f : Config p k L | IsAccessible f ∧ f.IsLegal})

theorem godsNumber_def (p : Parity) (k : CubeKind) (L : Type u) :
    godsNumber p k L =
      sSup (shortestSolveLen '' {f : Config p k L | IsAccessible f ∧ f.IsLegal}) := by rfl

theorem nonempty_legal_accessible {p : Parity} {k : CubeKind} {L : Type u} :
    {f : Config p k L | IsAccessible f ∧ f.IsLegal}.Nonempty :=
  ⟨fSolved, isAccessible_fSolved, isLegal_fSolved⟩

theorem godsNumber_le_of_forall_le {p : Parity} {k : CubeKind} {L : Type u} {B : Ordinal.{u}}
    (hB : ∀ f : Config p k L, IsAccessible f → f.IsLegal → shortestSolveLen f ≤ B) :
    BddAbove (shortestSolveLen '' {f : Config p k L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber p k L ≤ B := by
  have hbdd : BddAbove (shortestSolveLen '' {f : Config p k L | IsAccessible f ∧ f.IsLegal}) :=
    ⟨B, by rintro _ ⟨f, ⟨ha, hl⟩, rfl⟩; exact hB f ha hl⟩
  refine ⟨hbdd, csSup_le (nonempty_legal_accessible.image shortestSolveLen) ?_⟩
  rintro _ ⟨f, ⟨ha, hl⟩, rfl⟩
  exact hB f ha hl

/-! ### 5. Same-Action Equivalence $\sim$, Quotient Monoid $\mathbf{m}_L/{\sim}$, and $G_L$ -/

/-- Same-action equivalence $\vec{\sigma} \sim \vec{\tau}$ on $\mathbf{m}_L$: two basic sequences
are equivalent iff they yield the same terminal configuration for every configuration $f$. -/
def SameAction {p : Parity} {k : CubeKind} {L : Type u} (s t : BasicSeq p k L) : Prop :=
  ∀ f : Config p k L, s.act f = t.act f

theorem sameAction_def {p : Parity} {k : CubeKind} {L : Type u} (s t : BasicSeq p k L) :
    SameAction s t ↔ ∀ f : Config p k L, s.act f = t.act f := by rfl

/-- Multiplicative congruence on $\mathbf{m}_L$ (`BasicSeq p k L`) induced by `SameAction`. -/
noncomputable def sameActionCon (p : Parity) (k : CubeKind) (L : Type u) :
    Con (BasicSeq p k L) where
  r := SameAction
  iseqv := ⟨fun _ _ => rfl, fun h f => (h f).symm, fun h₁ h₂ f => (h₁ f).trans (h₂ f)⟩
  mul' := fun {τ₁ τ₂ σ₁ σ₂} hτ hσ f => by
    rw [BasicSeq.act_mul, BasicSeq.act_mul, hσ f, hτ (σ₂.act f)]

/-- Quotient monoid $\mathbf{m}_L / {\sim}$ of transfinite basic sequences modulo `SameAction`. -/
abbrev CubeMonoidQuot (p : Parity) (k : CubeKind) (L : Type u) : Type (u + 1) :=
  (sameActionCon p k L).Quotient

/-- Finite twist sequence $\sigma \in \mathbf{m}_L^{<\omega}$ represented as a list of basic twists
applied left-to-right. -/
abbrev FinTwistSeq (p : Parity) (k : CubeKind) (L : Type u) : Type u :=
  List (BasicTwist p k L)

/-- Cell permutation induced by applying a finite twist sequence `l` left-to-right. -/
noncomputable def finSeqPerm {p : Parity} {k : CubeKind} {L : Type u} :
    FinTwistSeq p k L → Equiv.Perm (Cell p k L)
  | [] => 1
  | t :: ts => finSeqPerm ts * t.toPerm

@[simp] theorem finSeqPerm_nil {p : Parity} {k : CubeKind} {L : Type u} :
    (finSeqPerm [] : Equiv.Perm (Cell p k L)) = 1 := by rfl

@[simp] theorem finSeqPerm_cons {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (ts : FinTwistSeq p k L) :
    finSeqPerm (t :: ts) = finSeqPerm ts * t.toPerm := by rfl

@[simp] theorem finSeqPerm_append {p : Parity} {k : CubeKind} {L : Type u}
    (l₁ l₂ : FinTwistSeq p k L) :
    finSeqPerm (l₁ ++ l₂) = finSeqPerm l₂ * finSeqPerm l₁ := by
  induction l₁ with
  | nil => simp
  | cons t ts ih => rw [List.cons_append, finSeqPerm_cons, ih, finSeqPerm_cons, mul_assoc]

@[simp] theorem act_ofList_eq_permAct {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (l : FinTwistSeq p k L) (f₀ : Labelling p k L X) :
    (BasicSeq.ofList l).act f₀ = permAct (finSeqPerm l) f₀ := by
  induction l generalizing f₀ with
  | nil => simp
  | cons t ts ih => rw [BasicSeq.act_ofList_cons, ih, finSeqPerm_cons, permAct_mul]

/-- Reversed inverse finite twist sequence $\langle T_k^{-1}, \dots, T_1^{-1} \rangle$. -/
def finSeqInv {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) : FinTwistSeq p k L :=
  l.reverse.map BasicTwist.inv

@[simp] theorem finSeqPerm_finSeqInv {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) :
    finSeqPerm (finSeqInv l) = (finSeqPerm l)⁻¹ := by
  induction l with
  | nil => simp [finSeqInv]
  | cons t ts ih =>
    rw [finSeqInv, List.reverse_cons, List.map_append, List.map_singleton, finSeqPerm_append,
      finSeqPerm_cons, finSeqPerm_nil, one_mul, BasicTwist.toPerm_inv, ← finSeqInv, ih,
      finSeqPerm_cons, mul_inv_rev]

theorem sameAction_ofList_iff {p : Parity} {k : CubeKind} {L : Type u}
    (l₁ l₂ : FinTwistSeq p k L) :
    SameAction (BasicSeq.ofList l₁) (BasicSeq.ofList l₂) ↔ finSeqPerm l₁ = finSeqPerm l₂ := by
  constructor
  · intro h
    suffices hinv : (finSeqPerm l₁)⁻¹ = (finSeqPerm l₂)⁻¹ from inv_injective hinv
    ext c : 1
    by_contra hne
    classical
    let f : Config p k L := fun d => if d = (finSeqPerm l₁)⁻¹ c then some .red else some .blue
    have hc := congrFun (h f) c
    simp only [act_ofList_eq_permAct, permAct_apply, f, ↓reduceIte] at hc
    rw [ite_eq_right_iff.mpr fun e => (hne e.symm).elim] at hc
    cases hc
  · intro h f
    simp [h]

/-- Equivalence relation on $\mathbf{m}_L^{<\omega}$ induced by `SameAction`. -/
def finSameActionSetoid (p : Parity) (k : CubeKind) (L : Type u) :
    Setoid (FinTwistSeq p k L) where
  r l₁ l₂ := SameAction (BasicSeq.ofList l₁) (BasicSeq.ofList l₂)
  iseqv := ⟨fun _ _ => rfl, fun h f => (h f).symm, fun h₁ h₂ f => (h₁ f).trans (h₂ f)⟩

/-- The finite Rubik's cube group $G_L = \mathbf{m}_L^{<\omega} / {\sim}$. -/
abbrev FinCubeGroup (p : Parity) (k : CubeKind) (L : Type u) : Type u :=
  Quotient (finSameActionSetoid p k L)

namespace FinCubeGroup

/-- Quotient projection $\mathbf{m}_L^{<\omega} \to G_L$. -/
@[expose] def mk {p : Parity} {k : CubeKind} {L : Type u} (l : FinTwistSeq p k L) :
    FinCubeGroup p k L :=
  Quotient.mk (finSameActionSetoid p k L) l

/-- Group multiplication on $G_L$: $[\tau][\sigma] = [\sigma \mathbin{++} \tau]$. -/
noncomputable def mulOp {p : Parity} {k : CubeKind} {L : Type u} :
    FinCubeGroup p k L → FinCubeGroup p k L → FinCubeGroup p k L :=
  Quotient.lift₂ (fun l₂ l₁ => mk (l₁ ++ l₂)) fun _ _ _ _ h₂ h₁ => by
    apply Quotient.sound
    change SameAction _ _
    rw [sameAction_ofList_iff, finSeqPerm_append, finSeqPerm_append,
      (sameAction_ofList_iff _ _).mp h₂, (sameAction_ofList_iff _ _).mp h₁]

/-- Group inversion on $G_L$: $[\sigma]^{-1} = [\mathrm{finSeqInv}\;\sigma]$. -/
noncomputable def invOp {p : Parity} {k : CubeKind} {L : Type u} :
    FinCubeGroup p k L → FinCubeGroup p k L :=
  Quotient.lift (fun l => mk (finSeqInv l)) fun _ _ h => by
    apply Quotient.sound
    change SameAction _ _
    rw [sameAction_ofList_iff, finSeqPerm_finSeqInv, finSeqPerm_finSeqInv,
      (sameAction_ofList_iff _ _).mp h]

/-- Group structure on $G_L = \mathbf{m}_L^{<\omega} / {\sim}$ with $[\tau][\sigma] =
[\sigma \mathbin{++} \tau]$ and $[\sigma]^{-1} = [\mathrm{finSeqInv}\;\sigma]$. -/
noncomputable instance instGroup {p : Parity} {k : CubeKind} {L : Type u} :
    Group (FinCubeGroup p k L) where
  one := mk []
  mul := mulOp
  inv := invOp
  one_mul q := by
    induction q using Quotient.ind
    apply Quotient.sound
    intro f; simp
  mul_one q := by
    induction q using Quotient.ind
    apply Quotient.sound
    intro f; simp
  inv_mul_cancel q := by
    induction q using Quotient.ind
    apply Quotient.sound
    change SameAction _ _
    rw [sameAction_ofList_iff]; simp [finSeqPerm_append]
  mul_assoc q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    apply Quotient.sound
    intro f; simp [List.append_assoc]

@[simp] theorem mk_nil {p : Parity} {k : CubeKind} {L : Type u} :
    (mk [] : FinCubeGroup p k L) = 1 := by rfl

@[simp] theorem mk_mul_mk {p : Parity} {k : CubeKind} {L : Type u}
    (l₂ l₁ : FinTwistSeq p k L) : mk l₂ * mk l₁ = mk (l₁ ++ l₂) := by
  change mulOp (mk l₂) (mk l₁) = mk (l₁ ++ l₂); rfl

@[simp] theorem mk_inv {p : Parity} {k : CubeKind} {L : Type u} (l : FinTwistSeq p k L) :
    (mk l)⁻¹ = mk (finSeqInv l) := by
  change invOp (mk l) = mk (finSeqInv l); rfl

/-- Canonical faithful group homomorphism $G_L \to \mathrm{Perm}(\mathrm{Cell})$. -/
noncomputable def toPermHom {p : Parity} {k : CubeKind} {L : Type u} :
    FinCubeGroup p k L →* Equiv.Perm (Cell p k L) where
  toFun := Quotient.lift finSeqPerm fun _ _ h => (sameAction_ofList_iff _ _).mp h
  map_one' := by
    change Quotient.lift finSeqPerm _ (mk []) = 1
    exact finSeqPerm_nil
  map_mul' q₂ q₁ := by
    induction q₂ using Quotient.ind
    induction q₁ using Quotient.ind
    change finSeqPerm (_ ++ _) = finSeqPerm _ * finSeqPerm _
    exact finSeqPerm_append _ _

theorem toPermHom_injective {p : Parity} {k : CubeKind} {L : Type u} :
    Function.Injective (toPermHom (p := p) (k := k) (L := L)) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind
  induction q₂ using Quotient.ind
  apply Quotient.sound
  exact (sameAction_ofList_iff _ _).mpr h

/-- Canonical injective monoid homomorphism embedding $G_L$ into $\mathbf{m}_L / {\sim}$. -/
noncomputable def toCubeMonoidQuot {p : Parity} {k : CubeKind} {L : Type u} :
    FinCubeGroup p k L →* CubeMonoidQuot p k L where
  toFun := Quotient.lift (fun l => (sameActionCon p k L).mk' (BasicSeq.ofList l))
    fun _ _ h => (Con.eq (sameActionCon p k L)).mpr h
  map_one' := by
    change (sameActionCon p k L).mk' (BasicSeq.ofList []) = 1
    rw [BasicSeq.ofList_nil, ← BasicSeq.one_def, map_one]
  map_mul' q₂ q₁ := by
    induction q₂ using Quotient.ind
    induction q₁ using Quotient.ind
    change (sameActionCon p k L).mk' (BasicSeq.ofList (_ ++ _)) =
      (sameActionCon p k L).mk' (BasicSeq.ofList _) *
        (sameActionCon p k L).mk' (BasicSeq.ofList _)
    rw [← map_mul, BasicSeq.ofList_append, BasicSeq.mul_def]

theorem toCubeMonoidQuot_injective {p : Parity} {k : CubeKind} {L : Type u} :
    Function.Injective (toCubeMonoidQuot (p := p) (k := k) (L := L)) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind
  induction q₂ using Quotient.ind
  apply Quotient.sound
  exact (Con.eq (sameActionCon p k L)).mp h

end FinCubeGroup

end Papers.arxiv_2502_01650
