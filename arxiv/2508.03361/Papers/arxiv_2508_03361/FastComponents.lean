module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.MinSpanningTree
public import PaperLib.Probability.Concentration.GeometricSumTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fast Components, Sequential Block Waiting, and Fast Crossing Bounds

Probabilistic traversal bounds within and between low-diameter fast components for Section 4 of
Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning
Tree Models* (`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `reachTimeFrom`, `reachTime`: directed temporal hitting times $\tau_i(x, y)$ and $\tau(x, y)$
  with finite-horizon measurability and shift-invariance under `rstMeasure μ`.
- `indepFun_prefix_shift`, `rstMeasure_real_inter_shift_eq_mul`: independence of the first `L`
  snapshots from `shift G L` under `rstMeasure μ`.
- `CanFollowBlocks`, `CanFollowBlocks.exists_temporalWalk`,
  `prob_not_canFollowBlocks_le_geomWaitTail`: sequential block-waiting predicate and Janson
  upper-tail bound under `rstMeasure μ`.
- `prob_fast_component_reachTime_gt_le`: fast traversal within a low-diameter fast component
  (`clm:fastmovement`).
- `crossEvent`, `exists_fast_crossing_pair`, `exists_fast_crossing_pair_symm`: high-probability
  crossing pair between parts of any nonempty bipartition of fast components (`clm:fastcrossing`).

## Source correspondence

- Section 4 (`arXiv:2508.03361v1`, `main.tex` L1117–1206): $\tau_i(x, y)$, `clm:fastmovement`,
  and `clm:fastcrossing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Papers.arxiv_2508_03361 ENNReal NNReal

/-! ### Directed hitting times and finite-horizon measurability -/

/-- Directed temporal hitting time $\tau_i(x, y)$: minimum number of snapshots starting from
snapshot `i` required to reach `y` from `x` (`⊤` if unreachable). -/
noncomputable def reachTimeFrom {V : Type*} (G : TemporalGraph V) (i : ℕ) (x y : V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | ReachableIn (shift G i) t x y})

theorem reachTimeFrom_def {V : Type*} (G : TemporalGraph V) (i : ℕ) (x y : V) :
    reachTimeFrom G i x y =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | ReachableIn (shift G i) t x y}) := by
  rfl

/-- Directed temporal hitting time $\tau(x, y) = \tau_0(x, y)$ starting from snapshot `0`. -/
noncomputable def reachTime {V : Type*} (G : TemporalGraph V) (x y : V) : ℕ∞ :=
  reachTimeFrom G 0 x y

theorem reachTime_def {V : Type*} (G : TemporalGraph V) (x y : V) :
    reachTime G x y = reachTimeFrom G 0 x y := by
  rfl

theorem reachTimeFrom_le_natCast_iff {V : Type*} (G : TemporalGraph V) (i : ℕ) (x y : V) (t : ℕ) :
    reachTimeFrom G i x y ≤ (t : ℕ∞) ↔ ReachableIn (shift G i) t x y := by
  rw [reachTimeFrom_def]
  constructor
  · intro hle
    by_contra hnot
    have hge : ∀ z ∈ (Nat.cast : ℕ → ℕ∞) '' {t' : ℕ | ReachableIn (shift G i) t' x y},
        ((t + 1 : ℕ) : ℕ∞) ≤ z := by
      rintro _ ⟨t', ht', rfl⟩
      have hgt : t < t' := by
        by_contra hle'
        exact hnot (ht'.mono (Nat.not_lt.mp hle'))
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hcontra : ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := (le_sInf hge).trans hle
    exact absurd (Nat.cast_le.mp hcontra) (by omega)
  · intro ht
    exact sInf_le ⟨t, ht, rfl⟩

@[simp]
theorem reachTime_le_natCast_iff {V : Type*} (G : TemporalGraph V) (x y : V) (t : ℕ) :
    reachTime G x y ≤ (t : ℕ∞) ↔ ReachableIn G t x y := by
  rw [reachTime_def, reachTimeFrom_le_natCast_iff, shift_zero]

@[simp]
theorem reachTimeFrom_self {V : Type*} (G : TemporalGraph V) (i : ℕ) (x : V) :
    reachTimeFrom G i x x = 0 :=
  le_antisymm ((reachTimeFrom_le_natCast_iff G i x x 0).mpr (reachableIn_refl _ 0 x)) bot_le

@[simp]
theorem reachTime_self {V : Type*} (G : TemporalGraph V) (x : V) : reachTime G x x = 0 :=
  reachTimeFrom_self G 0 x

theorem measurableSet_of_prefix' {V : Type*} [Finite V] (t : ℕ)
    {S : Set (TemporalGraph V)}
    (hS : ∀ G₁ G₂ : TemporalGraph V, (∀ s < t, G₁ s = G₂ s) → (G₁ ∈ S ↔ G₂ ∈ S)) :
    MeasurableSet S := by
  have hmeas : Measurable (fun G : TemporalGraph V ↦ (fun i : Fin t ↦ G i.1)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have heq : S = (fun G : TemporalGraph V ↦ (fun i : Fin t ↦ G i.1)) ⁻¹'
      {H : Fin t → SimpleGraph V | (fun s : ℕ ↦ if hs : s < t then H ⟨s, hs⟩ else ⊥) ∈ S} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hS G _ fun s hs ↦ by simp [hs]
  rw [heq]
  exact MeasurableSet.of_discrete.preimage hmeas

theorem temporalWalk_congr_prefix {V : Type*} {G₁ G₂ : TemporalGraph V} {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) {u v : V} (w : TemporalWalk G₁ t u v) :
    Nonempty (TemporalWalk G₂ t u v) :=
  ⟨{ length := w.length
     verts := w.verts
     times := w.times
     start_eq := w.start_eq
     end_eq := w.end_eq
     times_lt := w.times_lt
     times_strictMono := w.times_strictMono
     adj := fun i ↦ h (w.times i) (w.times_lt i) ▸ w.adj i }⟩

theorem reachableIn_congr_prefix {V : Type*} {G₁ G₂ : TemporalGraph V} {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) (u v : V) :
    ReachableIn G₁ t u v ↔ ReachableIn G₂ t u v :=
  ⟨fun ⟨w⟩ ↦ temporalWalk_congr_prefix h w,
   fun ⟨w⟩ ↦ temporalWalk_congr_prefix (fun s hs ↦ (h s hs).symm) w⟩

theorem measurableSet_reachableIn {V : Type*} [Finite V] (t : ℕ) (u v : V) :
    MeasurableSet {G : TemporalGraph V | ReachableIn G t u v} :=
  measurableSet_of_prefix' t fun _ _ h ↦ reachableIn_congr_prefix h u v

theorem rstMeasure_real_shift_preimage {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (k : ℕ) {B : Set (TemporalGraph V)} (hB : MeasurableSet B) :
    (rstMeasure μ).real ((fun G : TemporalGraph V ↦ shift G k) ⁻¹' B) = (rstMeasure μ).real B := by
  rw [measureReal_def, ← Measure.map_apply (measurable_shift k) hB, rstMeasure_map_shift μ k,
    measureReal_def]

private abbrev prefixShiftIdx (L : ℕ) : Bool → Type :=
  fun b ↦ Bool.rec (Fin L) ℕ b

/-- Under `rstMeasure μ`, the finite prefix `(G 0, ..., G (L - 1))` is independent of the shifted
tail `shift G L`. -/
theorem indepFun_prefix_shift {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (L : ℕ) :
    IndepFun (fun G : TemporalGraph V ↦ (fun i : Fin L ↦ G i.1))
      (fun G : TemporalGraph V ↦ shift G L) (rstMeasure μ) := by
  let f : (b : Bool) × prefixShiftIdx L b → ℕ := fun p ↦ match p with
    | ⟨false, i⟩ => i.1
    | ⟨true, t⟩ => L + t
  have hf_inj : Function.Injective f := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h
    · simp only [f, Fin.val_inj] at h; subst h; rfl
    · simp only [f] at h; omega
    · simp only [f] at h; omega
    · simp only [f, add_right_inj] at h; subst h; rfl
  have hall : iIndepFun (fun (p : (b : Bool) × prefixShiftIdx L b) (G : TemporalGraph V) ↦ G (f p))
      (rstMeasure μ) :=
    (iIndepFun_infinitePi (X := fun _ (F : SimpleGraph V) ↦ F)
      (fun _ ↦ measurable_id)).precomp hf_inj
  have hmeas_b : ∀ b : Bool,
      Measurable (fun (G : TemporalGraph V) (j : prefixShiftIdx L b) ↦ G (f ⟨b, j⟩)) :=
    fun b ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (f ⟨b, j⟩)
  have hbool : iIndepFun (fun (b : Bool) (G : TemporalGraph V) (j : prefixShiftIdx L b) ↦
      G (f ⟨b, j⟩)) (rstMeasure μ) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas_b]
    let e := MeasurableEquiv.piCurry (fun (b : Bool) (_ : prefixShiftIdx L b) ↦ SimpleGraph V)
    let g : TemporalGraph V → (p : (b : Bool) × prefixShiftIdx L b) → SimpleGraph V :=
      fun G p ↦ G (f p)
    have hcurry : (⇑e ∘ g) =
        fun (G : TemporalGraph V) (b : Bool) (j : prefixShiftIdx L b) ↦ G (f ⟨b, j⟩) := by
      ext; simp [e, g, Sigma.curry]
    have hg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply (f p)
    rw [← hcurry, ← Measure.map_map (μ := rstMeasure μ) e.measurable hg,
      hall.map_fun_eq_infinitePi_map (fun p ↦ measurable_pi_apply (f p))]
    dsimp only [e]
    rw [Measure.infinitePi_map_piCurry (μ := fun (b : Bool) (j : prefixShiftIdx L b) ↦
      Measure.map (fun G : TemporalGraph V ↦ G (f ⟨b, j⟩)) (rstMeasure μ))]
    congr 1; funext b
    exact ((iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j : prefixShiftIdx L b ↦ measurable_pi_apply (f ⟨b, j⟩))).mp
      (hall.precomp (g := fun j : prefixShiftIdx L b ↦ ⟨b, j⟩)
        (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2))).symm
  exact hbool.indepFun (by decide : false ≠ true)

theorem rstMeasure_real_inter_shift_eq_mul {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (L : ℕ)
    {A B : Set (TemporalGraph V)}
    (hA : ∀ G₁ G₂ : TemporalGraph V, (∀ s < L, G₁ s = G₂ s) → (G₁ ∈ A ↔ G₂ ∈ A))
    (hB : MeasurableSet B) :
    (rstMeasure μ).real (A ∩ (fun G ↦ shift G L) ⁻¹' B) =
      (rstMeasure μ).real A * (rstMeasure μ).real B := by
  let A₀ : Set (Fin L → SimpleGraph V) :=
    {H | (fun s : ℕ ↦ if hs : s < L then H ⟨s, hs⟩ else ⊥) ∈ A}
  have hA_eq : A = (fun G : TemporalGraph V ↦ (fun i : Fin L ↦ G i.1)) ⁻¹' A₀ := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A₀]
    exact hA G _ fun s hs ↦ by simp [hs]
  have hind := (indepFun_prefix_shift μ L).measure_inter_preimage_eq_mul A₀ B
    MeasurableSet.of_discrete hB
  rw [hA_eq, measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, rstMeasure_real_shift_preimage μ L hB]

/-! ### Sequential block-waiting and Janson concentration -/

/-- `CanFollowBlocks G L steps n` asserts that within `n` disjoint blocks of `L` snapshots each
(total horizon `n * L`), the directed steps in `steps` can be traversed sequentially in order,
each step `(u, v)` using at most one block of `L` snapshots. -/
def CanFollowBlocks {V : Type*} (G : TemporalGraph V) (L : ℕ) : List (V × V) → ℕ → Prop
  | [], _ => True
  | _ :: _, 0 => False
  | (u, v) :: rest, n + 1 =>
      (ReachableIn G L u v ∧ CanFollowBlocks (shift G L) L rest n) ∨
        CanFollowBlocks (shift G L) L ((u, v) :: rest) n

@[simp]
theorem canFollowBlocks_nil {V : Type*} (G : TemporalGraph V) (L n : ℕ) :
    CanFollowBlocks G L [] n ↔ True := by
  cases n <;> simp [CanFollowBlocks]

@[simp]
theorem canFollowBlocks_cons_zero {V : Type*} (G : TemporalGraph V) (L : ℕ)
    (p : V × V) (rest : List (V × V)) :
    CanFollowBlocks G L (p :: rest) 0 ↔ False := by
  simp [CanFollowBlocks]

theorem canFollowBlocks_cons_succ {V : Type*} (G : TemporalGraph V) (L : ℕ)
    (u v : V) (rest : List (V × V)) (n : ℕ) :
    CanFollowBlocks G L ((u, v) :: rest) (n + 1) ↔
      (ReachableIn G L u v ∧ CanFollowBlocks (shift G L) L rest n) ∨
        CanFollowBlocks (shift G L) L ((u, v) :: rest) n := by
  rfl

theorem CanFollowBlocks.tail {V : Type*} {G : TemporalGraph V} {L n : ℕ}
    {p : V × V} {rest : List (V × V)} (h : CanFollowBlocks G L (p :: rest) n) :
    CanFollowBlocks G L rest n := by
  induction n generalizing G p rest with
  | zero => simp at h
  | succ n ih =>
    rcases p with ⟨u, v⟩
    rw [canFollowBlocks_cons_succ] at h
    rcases h with ⟨_, hrest⟩ | hskip
    · cases rest with
      | nil => simp
      | cons q rest' =>
        rw [canFollowBlocks_cons_succ]
        exact Or.inr hrest
    · cases rest with
      | nil => simp
      | cons q rest' =>
        rw [canFollowBlocks_cons_succ]
        exact Or.inr (ih hskip)

private lemma canFollowBlocks_congr_prefix {V : Type*} {L : ℕ} :
    ∀ (n : ℕ) {G₁ G₂ : TemporalGraph V} (steps : List (V × V)),
      (∀ s < n * L, G₁ s = G₂ s) →
      (CanFollowBlocks G₁ L steps n ↔ CanFollowBlocks G₂ L steps n)
  | 0, _, _, steps, _ => by
    cases steps <;> simp
  | n + 1, G₁, G₂, steps, h => by
    cases steps with
    | nil => simp
    | cons p rest =>
      rcases p with ⟨u, v⟩
      have hL : ∀ s < L, G₁ s = G₂ s := fun s hs ↦ by
        apply h s; rw [Nat.succ_mul]; omega
      have hshift : ∀ s < n * L, shift G₁ L s = shift G₂ L s := fun s hs ↦ by
        simp only [shift_apply]
        apply h (L + s); rw [Nat.succ_mul]; omega
      simp only [canFollowBlocks_cons_succ]
      rw [reachableIn_congr_prefix hL u v,
        canFollowBlocks_congr_prefix n rest hshift,
        canFollowBlocks_congr_prefix n ((u, v) :: rest) hshift]

/-- Deterministic walk soundness of `CanFollowBlocks`: a contiguous chain of steps realized within
`n` blocks of length `L` yields a temporal walk within `n * L` snapshots visiting all endpoints. -/
theorem CanFollowBlocks.exists_temporalWalk {V : Type*} {G : TemporalGraph V} {L : ℕ} :
    ∀ (n : ℕ) {u v : V} {rest : List (V × V)},
      ((u, v) :: rest).IsChain (fun p q ↦ p.2 = q.1) →
      CanFollowBlocks G L ((u, v) :: rest) n →
      ∃ w : TemporalWalk G (n * L) u (((u, v) :: rest).getLast (List.cons_ne_nil _ _)).2,
        ∀ p ∈ (u, v) :: rest, p.2 ∈ w.visited
  | 0, _, _, _, _, h => by simp at h
  | n + 1, u, v, rest, hchain, hcan => by
    have hmul : L + n * L = (n + 1) * L := by rw [Nat.succ_mul, Nat.add_comm]
    rw [canFollowBlocks_cons_succ] at hcan
    rcases hcan with ⟨⟨w₁⟩, hrest⟩ | hskip
    · cases rest with
      | nil =>
        simp only [List.getLast_singleton]
        let w := (w₁.appendShift (TemporalWalk.nil (shift G L) (n * L) v)).mono (le_of_eq hmul)
        refine ⟨w, fun p hp ↦ ?_⟩
        dsimp only [w]
        rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
        rcases List.mem_cons.mp hp with rfl | hnil
        · exact Or.inl w₁.end_mem_visited
        · nomatch hnil
      | cons q rest' =>
        rcases q with ⟨v', z⟩
        rw [List.isChain_cons_cons] at hchain
        dsimp only at hchain
        rcases hchain with ⟨rfl, hchain'⟩
        rcases CanFollowBlocks.exists_temporalWalk n hchain' hrest with ⟨w₂, hw₂⟩
        simp only [List.getLast_cons_cons]
        let w := (w₁.appendShift w₂).mono (le_of_eq hmul)
        refine ⟨w, fun p hp ↦ ?_⟩
        dsimp only [w]
        rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl w₁.end_mem_visited
        · exact Or.inr (hw₂ p hp')
    · rcases CanFollowBlocks.exists_temporalWalk n hchain hskip with ⟨w₂, hw₂⟩
      let w := ((TemporalWalk.nil G L u).appendShift w₂).mono (le_of_eq hmul)
      refine ⟨w, fun p hp ↦ ?_⟩
      dsimp only [w]
      rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
      exact Or.inr (hw₂ p hp)

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top ν _)).trans probReal_univ.le

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    ν.real sᶜ = 1 - ν.real s := by
  rw [measureReal_compl hs, probReal_univ]

/-- **Janson sequential block-waiting tail bound**: if each block of `L` snapshots achieves step
`p` with probability at least `q p ∈ [0, 1]`, then the failure probability of
`CanFollowBlocks G L steps n` under `rstMeasure μ` is bounded above by
`geomWaitTail (steps.map q) n`. -/
theorem prob_not_canFollowBlocks_le_geomWaitTail {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (L : ℕ)
    (q : V × V → ℝ) (hq0 : ∀ p, 0 ≤ q p) (hq1 : ∀ p, q p ≤ 1)
    (hq_le : ∀ p, q p ≤ (rstMeasure μ).real {G | ReachableIn G L p.1 p.2})
    (steps : List (V × V)) (n : ℕ) :
    (rstMeasure μ).real {G | ¬ CanFollowBlocks G L steps n} ≤
      geomWaitTail (steps.map q) n := by
  let u : List (V × V) → ℕ → ℝ := fun xs k ↦ (rstMeasure μ).real {G | ¬ CanFollowBlocks G L xs k}
  refine geomWaitTail_rec_le u q hq0 hq1 (fun k ↦ ?_) (fun _ ↦ probReal_le_one' _ _)
    (fun x xs k ↦ measureReal_mono (fun G hnot hcan ↦ hnot hcan.tail)
      (measure_ne_top (rstMeasure μ) _))
    (fun x xs k ↦ ?_) steps n
  · simp [u]
  · rcases x with ⟨a, b⟩
    let p : ℝ := (rstMeasure μ).real {G | ReachableIn G L a b}
    refine ⟨p, hq_le (a, b), probReal_le_one' _ _, ?_⟩
    have hsub : {G : TemporalGraph V | ¬ CanFollowBlocks G L ((a, b) :: xs) (k + 1)} ⊆
        ({G | ReachableIn G L a b} ∩
          (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L xs k}) ∪
        ({G | ReachableIn G L a b}ᶜ ∩
          (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L ((a, b) :: xs) k}) := by
      intro G hG
      simp only [Set.mem_ofPred_eq, canFollowBlocks_cons_succ, not_or, not_and] at hG
      by_cases hr : ReachableIn G L a b
      · exact Or.inl ⟨hr, hG.1 hr⟩
      · exact Or.inr ⟨hr, hG.2⟩
    have hmeas1 : MeasurableSet {G' : TemporalGraph V | ¬ CanFollowBlocks G' L xs k} :=
      measurableSet_of_prefix' (k * L) fun _ _ h ↦
        not_congr (canFollowBlocks_congr_prefix k xs h)
    have hmeas2 : MeasurableSet {G' : TemporalGraph V | ¬ CanFollowBlocks G' L ((a, b) :: xs) k} :=
      measurableSet_of_prefix' (k * L) fun _ _ h ↦
        not_congr (canFollowBlocks_congr_prefix k ((a, b) :: xs) h)
    have hpref : ∀ G₁ G₂ : TemporalGraph V, (∀ s < L, G₁ s = G₂ s) →
        (G₁ ∈ {G | ReachableIn G L a b} ↔ G₂ ∈ {G | ReachableIn G L a b}) :=
      fun _ _ h ↦ reachableIn_congr_prefix h a b
    have hpref_compl : ∀ G₁ G₂ : TemporalGraph V, (∀ s < L, G₁ s = G₂ s) →
        (G₁ ∈ ({G | ReachableIn G L a b} : Set (TemporalGraph V))ᶜ ↔
          G₂ ∈ ({G | ReachableIn G L a b} : Set (TemporalGraph V))ᶜ) :=
      fun G₁ G₂ h ↦ not_congr (hpref G₁ G₂ h)
    calc u ((a, b) :: xs) (k + 1)
        ≤ (rstMeasure μ).real
            (({G | ReachableIn G L a b} ∩
              (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L xs k}) ∪
            ({G | ReachableIn G L a b}ᶜ ∩
              (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L ((a, b) :: xs) k})) :=
          measureReal_mono hsub (measure_ne_top (rstMeasure μ) _)
      _ ≤ (rstMeasure μ).real ({G | ReachableIn G L a b} ∩
              (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L xs k}) +
            (rstMeasure μ).real ({G | ReachableIn G L a b}ᶜ ∩
              (fun G ↦ shift G L) ⁻¹' {G' | ¬ CanFollowBlocks G' L ((a, b) :: xs) k}) :=
          measureReal_union_le _ _
      _ = p * u xs k + (1 - p) * u ((a, b) :: xs) k := by
          rw [rstMeasure_real_inter_shift_eq_mul μ L hpref hmeas1,
            rstMeasure_real_inter_shift_eq_mul μ L hpref_compl hmeas2,
            probReal_compl_eq _ (measurableSet_reachableIn L a b)]

theorem edgeProb_le_prob_reachableIn_one {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (p : V × V) :
    edgeProb μ s(p.1, p.2) ≤
      (rstMeasure μ).real {G : TemporalGraph V | ReachableIn G 1 p.1 p.2} := by
  have heval : (rstMeasure μ).map (fun G : TemporalGraph V ↦ G 0) = μ := by
    simpa [rstMeasure_def] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) (i := 0)
  have hsub : (fun G : TemporalGraph V ↦ G 0) ⁻¹' {F : SimpleGraph V | s(p.1, p.2) ∈ F.edgeSet} ⊆
      {G : TemporalGraph V | ReachableIn G 1 p.1 p.2} := fun G hG ↦
    ⟨TemporalWalk.single (T := 1) (t := 0) Nat.zero_lt_one hG⟩
  have hlhs : (rstMeasure μ).real ((fun G : TemporalGraph V ↦ G 0) ⁻¹'
      {F : SimpleGraph V | s(p.1, p.2) ∈ F.edgeSet}) = edgeProb μ s(p.1, p.2) := by
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      heval, ← measureReal_def, edgeProb_def]
  rw [← hlhs]
  exact measureReal_mono hsub (measure_ne_top (rstMeasure μ) _)

/-! ### Fast movement within fast components (`clm:fastmovement`) -/

private def walkSteps {V : Type*} {H : SimpleGraph V} : {u v : V} → H.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, @Walk.cons _ _ _ v _ _ q => (u, v) :: walkSteps q

private lemma walkSteps_mem_edgeSet {V : Type*} {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v) {e : V × V}, e ∈ walkSteps p → s(e.1, e.2) ∈ H.edgeSet
  | _, _, .nil, _, he => nomatch he
  | _, _, @Walk.cons _ _ _ _ _ hadj q, _, he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact hadj
    · exact walkSteps_mem_edgeSet q he'

private lemma walkSteps_map_weight {V : Type*} {H : SimpleGraph V} (w : Sym2 V → ℝ) :
    ∀ {u v : V} (p : H.Walk u v),
      (walkSteps p).map (fun e ↦ w s(e.1, e.2)) = p.edges.map w
  | _, _, .nil => rfl
  | _, _, @Walk.cons _ _ _ _ _ _ q => by
    simp [walkSteps, walkSteps_map_weight w q]

private lemma walkSteps_isChain {V : Type*} {H : SimpleGraph V} :
    ∀ {a b : V} (r : H.Walk a b),
      (walkSteps r).IsChain (fun x y ↦ x.2 = y.1)
  | _, _, .nil => .nil
  | _, _, @Walk.cons _ _ _ c _ _ r' => by
    cases r' with
    | nil => simp [walkSteps]
    | cons hadj' r'' =>
      simp only [walkSteps, List.isChain_cons_cons, true_and]
      exact walkSteps_isChain (.cons hadj' r'')

private lemma walkSteps_getLast_snd {V : Type*} {H : SimpleGraph V} :
    ∀ {a b : V} (r : H.Walk a b) (hne : walkSteps r ≠ []),
      ((walkSteps r).getLast hne).2 = b
  | _, _, .nil, hne => absurd rfl hne
  | _, _, @Walk.cons _ _ _ c _ _ r', _ => by
    cases r' with
    | nil => rfl
    | cons hadj' r'' =>
      simp only [walkSteps, List.getLast_cons_cons]
      exact walkSteps_getLast_snd (.cons hadj' r'') (by simp [walkSteps])

private lemma walkSteps_reachableIn {V : Type*} {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v) {G : TemporalGraph V} {n : ℕ},
      CanFollowBlocks G 1 (walkSteps p) n → ReachableIn G n u v
  | u, _, .nil, G, n, _ => reachableIn_refl G n u
  | u, _, @Walk.cons _ _ _ v _ hadj q, G, n, hcan => by
    have hch : ((u, v) :: walkSteps q).IsChain (fun x y ↦ x.2 = y.1) :=
      walkSteps_isChain (.cons hadj q)
    rcases CanFollowBlocks.exists_temporalWalk n hch hcan with ⟨w, _⟩
    have hend := walkSteps_getLast_snd (.cons hadj q) (by simp [walkSteps])
    change (((u, v) :: walkSteps q).getLast _).2 = _ at hend
    rw [hend, Nat.mul_one] at w
    exact ⟨w⟩

private lemma rpow_twelfth_powers {m : ℕ} (hm : 1 ≤ m) :
    let r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
    0 < r ∧
      (m : ℝ) = r ^ 12 ∧
      (m : ℝ) ^ ((1 : ℝ) / 6) = r ^ 2 ∧
      (m : ℝ) ^ ((1 : ℝ) / 4) = r ^ 3 := by
  intro r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hm_pos _
  refine ⟨hr_pos, ?_, ?_, ?_⟩
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num

private lemma log_le_twenty_add_div_twenty {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 20 + x / 20 := by
  have hx20 : 0 < x / 20 := by linarith
  have h1 : Real.log (x / 20) ≤ x / 20 - 1 := Real.log_le_sub_one_of_pos hx20
  have h2 : Real.log 20 ≤ 19 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)]
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith

/-- **Claim `clm:fastmovement` (Within fast components)**: inside any connected component `Q` of
the fast forest `F_fast` (where edges have weight at most `4m / α²` and `Q` has diameter at most
`m / β`), for `m ≥ 100^12` and any `q_s, q_t ∈ Q`, the hitting time exceeds `⌊5m / α⌋₊ - 1` (and
hence `5m / α`) with probability at most `exp(-α)`. -/
theorem prob_fast_component_reachTime_gt_le {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {F_fast : SimpleGraph V} (hF_acyclic : F_fast.IsAcyclic)
    {m : ℕ} (hm : 100 ^ 12 ≤ m)
    (hF_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e)
    (hF_weight : ∀ e ∈ F_fast.edgeSet,
      edgeWeight μ e ≤ 4 * (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2)
    (hF_diam : ∀ u v : V, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)))
    {q_s q_t : V} (hreach : F_fast.Reachable q_s q_t) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    let W₁ : ℕ := ⌊5 * (m : ℝ) / α⌋₊ - 1
    (rstMeasure μ).real {G | ((W₁ : ℕ) : ℕ∞) < reachTime G q_s q_t} ≤ Real.exp (-α) := by
  intro α W₁
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hr_pos, hm_eq, hα_raw, hβ_eq⟩ := rpow_twelfth_powers hm1
  set r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
  have hα_eq : α = r ^ 2 := hα_raw
  have hr100 : 100 ≤ r := by
    have h100 : (100 : ℝ) = ((100 : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h100]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)
  rcases hreach.exists_isPath with ⟨P, hP⟩
  let steps := walkSteps P
  cases hsteps : steps with
  | nil =>
    have hst : q_s = q_t := by
      cases P with
      | nil => rfl
      | cons _ _ => simp [steps, walkSteps] at hsteps
    subst hst
    have hemp : {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G q_s q_s} = ∅ := by
      ext G; simp
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _
  | cons s₀ rest =>
    let qs := steps.map (fun e ↦ edgeProb μ s(e.1, e.2))
    have hp₀_pos : 0 < α ^ 2 / (4 * (m : ℝ)) := by
      rw [hα_eq, hm_eq]; positivity
    have hq_bounds : ∀ q ∈ qs, α ^ 2 / (4 * (m : ℝ)) ≤ q ∧ q ≤ 1 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
      have heF : s(e.1, e.2) ∈ F_fast.edgeSet := walkSteps_mem_edgeSet P he
      have hle_w := hF_weight _ heF
      refine ⟨?_, edgeProb_le_one μ _⟩
      have hmul_le : α ^ 2 ≤ edgeProb μ s(e.1, e.2) * (4 * (m : ℝ)) := by
        have hpos_p : 0 < edgeProb μ s(e.1, e.2) := hF_prob _ heF
        have hα2_pos : 0 < α ^ 2 := by rw [hα_eq]; positivity
        have hw_le : (edgeProb μ s(e.1, e.2))⁻¹ ≤ 4 * (m : ℝ) / α ^ 2 := by
          rw [← edgeWeight_def]; exact hle_w
        have h1 := mul_le_mul_of_nonneg_left hw_le hpos_p.le
        rw [mul_inv_cancel₀ hpos_p.ne', mul_div_assoc'] at h1
        simpa only [one_mul] using (le_div_iff₀ hα2_pos).mp h1
      exact (div_le_iff₀ (by rw [hm_eq]; positivity)).mpr hmul_le
    set μ_P : ℝ := (qs.map (·⁻¹)).sum
    have hμ_ge_one : 1 ≤ μ_P := by
      have hqs_eq : qs =
          edgeProb μ s(s₀.1, s₀.2) :: rest.map (fun e ↦ edgeProb μ s(e.1, e.2)) := by
        simp [qs, hsteps]
      have hmem0 : edgeProb μ s(s₀.1, s₀.2) ∈ qs := by rw [hqs_eq]; exact List.mem_cons_self
      have h1 : 1 ≤ (edgeProb μ s(s₀.1, s₀.2))⁻¹ :=
        one_le_inv₀ (lt_of_lt_of_le hp₀_pos (hq_bounds _ hmem0).1) |>.mpr (hq_bounds _ hmem0).2
      have hnn : 0 ≤ ((rest.map (fun e ↦ edgeProb μ s(e.1, e.2))).map (·⁻¹)).sum :=
        List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨q, hq_rest, rfl⟩
          rcases List.mem_map.mp hq_rest with ⟨e, _, rfl⟩
          exact inv_nonneg.mpr (edgeProb_nonneg μ s(e.1, e.2))
      dsimp only [μ_P]
      rw [hqs_eq, List.map_cons, List.sum_cons]
      linarith
    have hμ_le : μ_P ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hmap : qs.map (·⁻¹) = (walkSteps P).map (fun e ↦ edgeWeight μ s(e.1, e.2)) := by
        simp [qs, steps, List.map_map, Function.comp_def, edgeWeight_def]
      dsimp only [μ_P]
      rw [hmap, walkSteps_map_weight, ← walkWeight_def,
        ← treePathWeight_eq_walkWeight hF_acyclic (edgeWeight μ) hP]
      exact hF_diam q_s q_t hreach
    have hμ_le_r9 : μ_P ≤ r ^ 9 := by
      have h1 : (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)) = r ^ 9 := by
        rw [hβ_eq, hm_eq]; field_simp
      exact hμ_le.trans_eq h1
    have hW₁_ge : 4.9 * r ^ 10 ≤ (W₁ : ℝ) := by
      have hfl : 5 * (m : ℝ) / α - 1 ≤ (⌊5 * (m : ℝ) / α⌋₊ : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hratio : 5 * (m : ℝ) / α = 5 * r ^ 10 := by
        rw [hα_eq, hm_eq]; field_simp
      have hge1 : 1 ≤ ⌊5 * (m : ℝ) / α⌋₊ := by
        rw [Nat.one_le_floor_iff, hratio]
        nlinarith [pow_pos hr_pos 10, show (100 : ℝ) ^ 10 ≤ r ^ 10 by gcongr]
      dsimp only [W₁]
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have hr10 : (100 : ℝ) ^ 10 ≤ r ^ 10 := by gcongr
      linarith
    set lam : ℝ := (W₁ : ℝ) / μ_P
    have hμ_pos : 0 < μ_P := lt_of_lt_of_le zero_lt_one hμ_ge_one
    have hlam_ge : 490 ≤ lam := by
      have h1 : 4.9 * r ≤ lam := by
        rw [le_div_iff₀ hμ_pos]
        calc 4.9 * r * μ_P ≤ 4.9 * r * r ^ 9 := by gcongr
          _ = 4.9 * r ^ 10 := by ring
          _ ≤ (W₁ : ℝ) := hW₁_ge
      linarith
    have hlam_ge_one : 1 ≤ lam := by linarith
    have hsub_event : {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G q_s q_t} ⊆
        {G : TemporalGraph V | ¬ CanFollowBlocks G 1 steps W₁} := by
      intro G hG hcan
      exact not_le_of_gt hG ((reachTime_le_natCast_iff G q_s q_t W₁).mpr
        (walkSteps_reachableIn P hcan))
    have hjanson := (measureReal_mono (μ := rstMeasure μ) hsub_event (measure_ne_top _ _)).trans
      ((prob_not_canFollowBlocks_le_geomWaitTail μ 1 (fun e ↦ edgeProb μ s(e.1, e.2))
        (fun e ↦ edgeProb_nonneg μ _) (fun e ↦ edgeProb_le_one μ _)
        (edgeProb_le_prob_reachableIn_one μ) steps W₁).trans
        (geomWaitTail_le_exp hp₀_pos (fun q hq ↦ (hq_bounds q hq).1)
          (fun q hq ↦ (hq_bounds q hq).2) hlam_ge_one (by
            change lam * μ_P ≤ (W₁ : ℝ)
            rw [div_mul_cancel₀ _ hμ_pos.ne'])))
    have hexp_le : -(α ^ 2 / (4 * (m : ℝ))) * μ_P * (lam - 1 - Real.log lam) ≤ -α := by
      have hlog := log_le_twenty_add_div_twenty (lt_of_lt_of_le zero_lt_one hlam_ge_one)
      have hterm : 4 * r ^ 10 ≤ μ_P * (lam - 1 - Real.log lam) := by
        have h1 : 0.9 * lam ≤ lam - 1 - Real.log lam := by linarith
        have h2 : 0.9 * (W₁ : ℝ) ≤ μ_P * (lam - 1 - Real.log lam) := by
          calc 0.9 * (W₁ : ℝ) = μ_P * (0.9 * lam) := by
                dsimp only [lam]; field_simp [hμ_pos.ne']
            _ ≤ μ_P * (lam - 1 - Real.log lam) := mul_le_mul_of_nonneg_left h1 hμ_pos.le
        linarith
      have hp₀_eq : α ^ 2 / (4 * (m : ℝ)) = 1 / (4 * r ^ 8) := by
        rw [hα_eq, hm_eq]; field_simp
      rw [hp₀_eq, hα_eq]
      have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ 1 / (4 * r ^ 8))
      have hsimpl : 1 / (4 * r ^ 8) * (4 * r ^ 10) = r ^ 2 := by field_simp
      linarith
    exact hjanson.trans (Real.exp_le_exp.mpr hexp_le)

/-! ### Crossing between fast components (`clm:fastcrossing`) -/

/-- Single-snapshot event $\Lambda_{Q_1, Q_2}$ that an edge crosses between fast components `Q₁`
and `Q₂`. -/
def crossEvent {V : Type*} (F_fast : SimpleGraph V)
    (Q₁ Q₂ : F_fast.ConnectedComponent) : Set (SimpleGraph V) :=
  {F : SimpleGraph V | ∃ q ∈ Q₁.supp, ∃ q' ∈ Q₂.supp, F.Adj q q'}

private lemma crossEvent_symm {V : Type*} (F_fast : SimpleGraph V)
    (Q₁ Q₂ : F_fast.ConnectedComponent) :
    crossEvent F_fast Q₁ Q₂ = crossEvent F_fast Q₂ Q₁ := by
  ext F
  exact ⟨fun ⟨q, hq, q', hq', hadj⟩ ↦ ⟨q', hq', q, hq, hadj.symm⟩,
    fun ⟨q', hq', q, hq, hadj⟩ ↦ ⟨q, hq, q', hq', hadj.symm⟩⟩

private lemma exists_crossEvent_of_connected {V : Type*} {F_fast : SimpleGraph V}
    {A B : Set F_fast.ConnectedComponent} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Set.univ)
    {F : SimpleGraph V} (hF : F.Connected) :
    ∃ Q₁ ∈ A, ∃ Q₂ ∈ B, F ∈ crossEvent F_fast Q₁ Q₂ := by
  rcases hA with ⟨Q₀, hQ₀⟩
  rcases hB with ⟨Q₁, hQ₁⟩
  rcases Q₀.exists_rep with ⟨x₀, rfl⟩
  rcases Q₁.exists_rep with ⟨x₁, rfl⟩
  rcases hF x₀ x₁ with ⟨p⟩
  have hwalk : ∀ {u v : V} (q : F.Walk u v),
      F_fast.connectedComponentMk u ∈ A → F_fast.connectedComponentMk v ∈ B →
      ∃ Q ∈ A, ∃ Q' ∈ B, F ∈ crossEvent F_fast Q Q' := by
    intro u v q
    induction q with
    | nil =>
      intro hu hv
      exact absurd hv (Set.disjoint_left.mp hAB_disj hu)
    | @cons a b c hab q' ih =>
      intro ha hc
      have hb_univ : F_fast.connectedComponentMk b ∈ A ∪ B := by rw [hAB_univ]; trivial
      rcases hb_univ with hbA | hbB
      · exact ih hbA hc
      · exact ⟨F_fast.connectedComponentMk a, ha, F_fast.connectedComponentMk b, hbB,
          a, ConnectedComponent.connectedComponentMk_mem, b,
          ConnectedComponent.connectedComponentMk_mem, hab⟩
  exact hwalk p hQ₀ hQ₁

private lemma exists_heavy_crossEvent {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {G F_fast : SimpleGraph V} (hμ : μ {F | F ≤ G ∧ F.IsTree}ᶜ = 0)
    {m : ℕ} (hm : 100 ^ 12 ≤ m)
    (hF_comps : (Nat.card F_fast.ConnectedComponent : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 + 1 + 12 * ((m : ℝ) ^ ((1 : ℝ) / 4)))
    {A B : Set F_fast.ConnectedComponent} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Set.univ) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    ∃ Q ∈ A, ∃ Q' ∈ B, 1 / α ^ 4 ≤ μ.real (crossEvent F_fast Q Q') := by
  classical
  intro α
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hr_pos, _, hα_raw, hβ_eq⟩ := rpow_twelfth_powers hm1
  set r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
  have hα_eq : α = r ^ 2 := hα_raw
  have hr100 : 100 ≤ r := by
    have h100 : (100 : ℝ) = ((100 : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h100]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)
  have : Fintype F_fast.ConnectedComponent := Fintype.ofFinite _
  let Af := A.toFinset
  let Bf := B.toFinset
  have hsub_conn : {F : SimpleGraph V | F.Connected}ᶜ ⊆ {F | F ≤ G ∧ F.IsTree}ᶜ := fun F hF hFT ↦
    hF hFT.2.connected
  have hprob_conn : μ.real {F : SimpleGraph V | F.Connected} = 1 := by
    have hcompl0 : μ.real {F : SimpleGraph V | F.Connected}ᶜ = 0 := by
      rw [measureReal_def, measure_mono_null hsub_conn hμ, ENNReal.toReal_zero]
    have hc := probReal_compl_eq μ (s := {F : SimpleGraph V | F.Connected})
      MeasurableSet.of_discrete
    linarith
  have hcover : {F : SimpleGraph V | F.Connected} ⊆
      ⋃ p ∈ Af ×ˢ Bf, crossEvent F_fast p.1 p.2 := by
    intro F hF
    rcases exists_crossEvent_of_connected hA hB hAB_disj hAB_univ hF with
      ⟨Q, hQ, Q', hQ', hcross⟩
    exact Set.mem_iUnion₂.mpr
      ⟨(Q, Q'), Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hQ, Set.mem_toFinset.mpr hQ'⟩,
        hcross⟩
  have hsum_ge : 1 ≤ ∑ p ∈ Af ×ˢ Bf, μ.real (crossEvent F_fast p.1 p.2) := by
    calc (1 : ℝ) = μ.real {F : SimpleGraph V | F.Connected} := hprob_conn.symm
      _ ≤ μ.real (⋃ p ∈ Af ×ˢ Bf, crossEvent F_fast p.1 p.2) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ p ∈ Af ×ˢ Bf, μ.real (crossEvent F_fast p.1 p.2) :=
          measureReal_biUnion_finset_le (Af ×ˢ Bf) fun p ↦ crossEvent F_fast p.1 p.2
  have hcard_sum : Af.card + Bf.card ≤ Nat.card F_fast.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card,
      ← Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hAB_disj)]
    exact Finset.card_le_univ _
  have hcard_prod : ((Af ×ˢ Bf).card : ℝ) ≤ α ^ 4 := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : (Af.card : ℝ) + (Bf.card : ℝ) ≤ r ^ 4 + 1 + 12 * r ^ 3 := by
      have hc : (Af.card : ℝ) + (Bf.card : ℝ) ≤ (Nat.card F_fast.ConnectedComponent : ℝ) := by
        exact_mod_cast hcard_sum
      have hfc : (Nat.card F_fast.ConnectedComponent : ℝ) ≤ r ^ 4 + 1 + 12 * r ^ 3 := by
        have h' := hF_comps
        rw [hα_raw, hβ_eq] at h'
        nlinarith [sq (r ^ 2)]
      linarith
    have h2 : (Af.card : ℝ) + (Bf.card : ℝ) ≤ 2 * r ^ 4 := by
      nlinarith [pow_pos hr_pos 3]
    have hamgm : 4 * ((Af.card : ℝ) * (Bf.card : ℝ)) ≤ ((Af.card : ℝ) + (Bf.card : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((Af.card : ℝ) - (Bf.card : ℝ))]
    rw [hα_eq]
    nlinarith [pow_pos hr_pos 4]
  have hα4_pos : 0 < α ^ 4 := by rw [hα_eq]; positivity
  by_contra hall
  push Not at hall
  have hne_prod : (Af ×ˢ Bf).Nonempty := by
    rcases hA with ⟨Q, hQ⟩; rcases hB with ⟨Q', hQ'⟩
    exact ⟨(Q, Q'), Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hQ, Set.mem_toFinset.mpr hQ'⟩⟩
  have hsum_lt : ∑ p ∈ Af ×ˢ Bf, μ.real (crossEvent F_fast p.1 p.2) < 1 := by
    calc ∑ p ∈ Af ×ˢ Bf, μ.real (crossEvent F_fast p.1 p.2)
        < ∑ _p ∈ Af ×ˢ Bf, (1 / α ^ 4) := Finset.sum_lt_sum_of_nonempty hne_prod fun p hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact hall p.1 (Set.mem_toFinset.mp h1) p.2 (Set.mem_toFinset.mp h2)
      _ = ((Af ×ˢ Bf).card : ℝ) * (1 / α ^ 4) := by simp
      _ ≤ α ^ 4 * (1 / α ^ 4) := by gcongr
      _ = 1 := mul_one_div_cancel hα4_pos.ne'
  linarith

private lemma prob_no_crossEvent_within {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (F_fast : SimpleGraph V) (Q Q' : F_fast.ConnectedComponent) (k : ℕ) :
    (rstMeasure μ).real {G : TemporalGraph V | ∀ s < k, G s ∉ crossEvent F_fast Q Q'} =
      (1 - μ.real (crossEvent F_fast Q Q')) ^ k := by
  induction k with
  | zero =>
    have huniv : {G : TemporalGraph V | ∀ s < 0, G s ∉ crossEvent F_fast Q Q'} = Set.univ := by
      ext G; simp
    rw [huniv, probReal_univ, pow_zero]
  | succ k ih =>
    have heq : {G : TemporalGraph V | ∀ s < k + 1, G s ∉ crossEvent F_fast Q Q'} =
        {G : TemporalGraph V | G 0 ∉ crossEvent F_fast Q Q'} ∩
          (fun G ↦ shift G 1) ⁻¹'
            {G' : TemporalGraph V | ∀ s < k, G' s ∉ crossEvent F_fast Q Q'} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shift_apply]
      constructor
      · intro h
        exact ⟨h 0 (Nat.zero_lt_succ k), fun s hs ↦ h (1 + s) (by omega)⟩
      · rintro ⟨h0, hs⟩ s hlt
        cases s with
        | zero => exact h0
        | succ s' => simpa [Nat.add_comm] using hs s' (by omega)
    have hmeasB : MeasurableSet {G' : TemporalGraph V | ∀ s < k, G' s ∉ crossEvent F_fast Q Q'} :=
      measurableSet_of_prefix' k fun _ _ h ↦ forall₂_congr fun s hs ↦ by rw [h s hs]
    have hprob0 : (rstMeasure μ).real {G : TemporalGraph V | G 0 ∉ crossEvent F_fast Q Q'} =
        1 - μ.real (crossEvent F_fast Q Q') := by
      have heval : (rstMeasure μ).map (fun G : TemporalGraph V ↦ G 0) = μ := by
        simpa [rstMeasure_def] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) (i := 0)
      have hpre : {G : TemporalGraph V | G 0 ∉ crossEvent F_fast Q Q'} =
          (fun G : TemporalGraph V ↦ G 0) ⁻¹' (crossEvent F_fast Q Q')ᶜ := rfl
      rw [hpre, measureReal_def,
        ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
        heval, ← measureReal_def, probReal_compl_eq μ MeasurableSet.of_discrete]
    rw [heq, rstMeasure_real_inter_shift_eq_mul μ 1
      (fun G₁ G₂ h ↦ by simp [h 0 Nat.zero_lt_one]) hmeasB, hprob0, ih, pow_succ']

private lemma prob_fast_crossing_of_heavy_crossEvent {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {G F_fast : SimpleGraph V} (hG_conn : G.Connected) (hF_acyclic : F_fast.IsAcyclic)
    {m : ℕ} (hm : 100 ^ 12 ≤ m) (hm_eq : G.edgeSet.ncard = m)
    (hF_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e)
    (hF_weight : ∀ e ∈ F_fast.edgeSet,
      edgeWeight μ e ≤ 4 * (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2)
    (hF_diam : ∀ u v : V, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)))
    {Q Q' : F_fast.ConnectedComponent}
    (hQQ' : 1 / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 ≤ μ.real (crossEvent F_fast Q Q')) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    let W_cross : ℕ := ⌊11 * (m : ℝ) / α⌋₊
    1 - 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤
      (rstMeasure μ).real {𝒢 | ∀ i < m ^ 2, ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp,
        reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)} := by
  classical
  intro α W_cross
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hG_conn.nonempty
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hr_pos, hm_r12, hα_r2, _⟩ := rpow_twelfth_powers hm1
  set r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
  have hα_eq : α = r ^ 2 := hα_r2
  have hr100 : 100 ≤ r := by
    have h100 : (100 : ℝ) = ((100 : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h100]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  set W₁ : ℕ := ⌊5 * (m : ℝ) / α⌋₊ - 1 with hW₁_def
  set W_mid : ℕ := ⌈(m : ℝ) / α⌉₊ with hWmid_def
  have hW_sum : W₁ + W_mid + W₁ ≤ W_cross := by
    have hW₁_le : (W₁ : ℝ) ≤ 5 * (m : ℝ) / α - 1 := by
      have hge1 : 1 ≤ ⌊5 * (m : ℝ) / α⌋₊ := by
        rw [Nat.one_le_floor_iff, hα_eq, hm_r12]
        have : 5 * r ^ 12 / r ^ 2 = 5 * r ^ 10 := by field_simp
        rw [this]; nlinarith [pow_pos hr_pos 10, show (100 : ℝ) ^ 10 ≤ r ^ 10 by gcongr]
      rw [hW₁_def, Nat.cast_sub hge1, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ 5 * (m : ℝ) / α)]
    have hWmid_lt : (W_mid : ℝ) < (m : ℝ) / α + 1 := by
      rw [hWmid_def]; exact Nat.ceil_lt_add_one (by positivity)
    have hlin : (5 * (m : ℝ) / α - 1) + ((m : ℝ) / α + 1) + (5 * (m : ℝ) / α - 1) =
        11 * (m : ℝ) / α - 1 := by ring
    exact Nat.le_floor (by push_cast; linarith)
  have hmid_prob :
      (rstMeasure μ).real {G : TemporalGraph V | ∀ s < W_mid, G s ∉ crossEvent F_fast Q Q'} ≤
        Real.exp (-α) := by
    rw [prob_no_crossEvent_within]
    have hQQ'_α : 1 / α ^ 4 ≤ μ.real (crossEvent F_fast Q Q') := hQQ'
    have h1sub : 1 - μ.real (crossEvent F_fast Q Q') ≤ Real.exp (-(1 / α ^ 4)) := by
      linarith [Real.add_one_le_exp (-(1 / α ^ 4)), hQQ'_α]
    have hnn : 0 ≤ 1 - μ.real (crossEvent F_fast Q Q') :=
      sub_nonneg.mpr (probReal_le_one' μ _)
    calc (1 - μ.real (crossEvent F_fast Q Q')) ^ W_mid
        ≤ (Real.exp (-(1 / α ^ 4))) ^ W_mid := pow_le_pow_left₀ hnn h1sub W_mid
      _ = Real.exp (-((W_mid : ℝ) / α ^ 4)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-α) := by
          apply Real.exp_le_exp.mpr
          have hceil : (m : ℝ) / α ≤ (W_mid : ℝ) := by rw [hWmid_def]; exact Nat.le_ceil _
          have hα4_pos : 0 < α ^ 4 := pow_pos hα_pos 4
          have hdiv : ((m : ℝ) / α) / α ^ 4 ≤ (W_mid : ℝ) / α ^ 4 :=
            div_le_div_of_nonneg_right hceil hα4_pos.le
          have hid : ((m : ℝ) / α) / α ^ 4 = α := by
            rw [hα_eq, hm_r12]; field_simp
          linarith
  let badAt (i : ℕ) : Set (TemporalGraph V) :=
    {𝒢 | ¬ ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp, reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)}
  let badCross (i : ℕ) : Set (TemporalGraph V) :=
    {𝒢 | ∀ s < W_mid, shift 𝒢 (i + W₁) s ∉ crossEvent F_fast Q Q'}
  let badLeg1 (i : ℕ) (q_s q : V) : Set (TemporalGraph V) :=
    {𝒢 | ((W₁ : ℕ) : ℕ∞) < reachTimeFrom 𝒢 i q_s q}
  let badLeg2 (i : ℕ) (q' q_t' : V) : Set (TemporalGraph V) :=
    {𝒢 | ((W₁ : ℕ) : ℕ∞) < reachTimeFrom 𝒢 (i + W₁ + W_mid) q' q_t'}
  let Qf := Q.supp.toFinset
  let Q'f := Q'.supp.toFinset
  have hbadAt_sub : ∀ i : ℕ, badAt i ⊆
      badCross i ∪ (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2) ∪
        (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2) := by
    intro i 𝒢 h𝒢
    by_cases hcr : 𝒢 ∈ badCross i
    · exact Or.inl (Or.inl hcr)
    · by_cases hl1 : ∃ p ∈ Qf ×ˢ Qf, 𝒢 ∈ badLeg1 i p.1 p.2
      · rcases hl1 with ⟨p, hp, hlp⟩
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hlp⟩))
      · by_cases hl2 : ∃ p ∈ Q'f ×ˢ Q'f, 𝒢 ∈ badLeg2 i p.1 p.2
        · rcases hl2 with ⟨p, hp, hlp⟩
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hlp⟩)
        · exfalso
          apply h𝒢
          intro q_s hqs q_t' hqt'
          rw [reachTimeFrom_le_natCast_iff]
          simp only [badCross, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hcr
          rcases hcr with ⟨s, hs_lt, q, hq, q', hq', hadj⟩
          have hr1 : ReachableIn (shift 𝒢 i) W₁ q_s q := by
            rw [← reachTimeFrom_le_natCast_iff]
            by_contra hnot
            exact hl1 ⟨(q_s, q), Finset.mem_product.mpr
              ⟨Set.mem_toFinset.mpr hqs, Set.mem_toFinset.mpr hq⟩, not_le.mp hnot⟩
          have hr2 : ReachableIn (shift 𝒢 (i + W₁)) W_mid q q' :=
            ⟨TemporalWalk.single (T := W_mid) (t := s) hs_lt hadj⟩
          have hr3 : ReachableIn (shift 𝒢 (i + W₁ + W_mid)) W₁ q' q_t' := by
            rw [← reachTimeFrom_le_natCast_iff]
            by_contra hnot
            exact hl2 ⟨(q', q_t'), Finset.mem_product.mpr
              ⟨Set.mem_toFinset.mpr hq', Set.mem_toFinset.mpr hqt'⟩, not_le.mp hnot⟩
          have hr12 : ReachableIn (shift 𝒢 i) (W₁ + W_mid) q_s q' := by
            refine hr1.trans_shift ?_
            rwa [shift_shift]
          have hr123 : ReachableIn (shift 𝒢 i) (W₁ + W_mid + W₁) q_s q_t' := by
            refine hr12.trans_shift ?_
            rwa [shift_shift, ← Nat.add_assoc]
          exact hr123.mono hW_sum
  have hshift_reachTime : ∀ (k : ℕ) (x y : V),
      (rstMeasure μ).real {𝒢 : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTimeFrom 𝒢 k x y} =
        (rstMeasure μ).real {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G x y} := by
    intro k x y
    have hpre : {𝒢 : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTimeFrom 𝒢 k x y} =
        (fun 𝒢 : TemporalGraph V ↦ shift 𝒢 k) ⁻¹'
          {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G x y} := by
      ext 𝒢
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le.symm,
        reachTimeFrom_le_natCast_iff, reachTime_le_natCast_iff]
    have hmeas : MeasurableSet {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G x y} := by
      have heq : {G : TemporalGraph V | ((W₁ : ℕ) : ℕ∞) < reachTime G x y} =
          {G : TemporalGraph V | ReachableIn G W₁ x y}ᶜ := by
        ext G; simp [← not_le]
      rw [heq]
      exact (measurableSet_reachableIn W₁ x y).compl
    rw [hpre, rstMeasure_real_shift_preimage μ k hmeas]
  have hbadAt_prob : ∀ i : ℕ,
      (rstMeasure μ).real (badAt i) ≤
        (1 + 2 * (Nat.card V : ℝ) ^ 2) * Real.exp (-α) := by
    intro i
    have hcr_prob : (rstMeasure μ).real (badCross i) ≤ Real.exp (-α) := by
      have hpre : badCross i = (fun 𝒢 : TemporalGraph V ↦ shift 𝒢 (i + W₁)) ⁻¹'
          {G : TemporalGraph V | ∀ s < W_mid, G s ∉ crossEvent F_fast Q Q'} := rfl
      have hmeas : MeasurableSet
          {G : TemporalGraph V | ∀ s < W_mid, G s ∉ crossEvent F_fast Q Q'} :=
        measurableSet_of_prefix' W_mid fun _ _ h ↦ forall₂_congr fun s hs ↦ by rw [h s hs]
      rw [hpre, rstMeasure_real_shift_preimage μ (i + W₁) hmeas]
      exact hmid_prob
    have hl1_prob : (rstMeasure μ).real (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2) ≤
        (Nat.card V : ℝ) ^ 2 * Real.exp (-α) := by
      calc (rstMeasure μ).real (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2)
          ≤ ∑ p ∈ Qf ×ˢ Qf, (rstMeasure μ).real (badLeg1 i p.1 p.2) :=
            measureReal_biUnion_finset_le (Qf ×ˢ Qf) fun p ↦ badLeg1 i p.1 p.2
        _ ≤ ∑ _p ∈ Qf ×ˢ Qf, Real.exp (-α) := Finset.sum_le_sum fun p hp ↦ by
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            dsimp only [badLeg1]
            rw [hshift_reachTime, hW₁_def]
            exact prob_fast_component_reachTime_gt_le μ hF_acyclic hm hF_prob hF_weight hF_diam
              (ConnectedComponent.exact ((Set.mem_toFinset.mp h1).trans
                (Set.mem_toFinset.mp h2).symm))
        _ = ((Qf.card : ℝ) ^ 2) * Real.exp (-α) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, sq]
        _ ≤ (Nat.card V : ℝ) ^ 2 * Real.exp (-α) := by
            have hc : (Qf.card : ℝ) ≤ (Nat.card V : ℝ) := by
              rw [Nat.card_eq_fintype_card]; exact_mod_cast Finset.card_le_univ Qf
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (Real.exp_nonneg _)
    have hl2_prob : (rstMeasure μ).real (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2) ≤
        (Nat.card V : ℝ) ^ 2 * Real.exp (-α) := by
      calc (rstMeasure μ).real (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2)
          ≤ ∑ p ∈ Q'f ×ˢ Q'f, (rstMeasure μ).real (badLeg2 i p.1 p.2) :=
            measureReal_biUnion_finset_le (Q'f ×ˢ Q'f) fun p ↦ badLeg2 i p.1 p.2
        _ ≤ ∑ _p ∈ Q'f ×ˢ Q'f, Real.exp (-α) := Finset.sum_le_sum fun p hp ↦ by
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            dsimp only [badLeg2]
            rw [hshift_reachTime, hW₁_def]
            exact prob_fast_component_reachTime_gt_le μ hF_acyclic hm hF_prob hF_weight hF_diam
              (ConnectedComponent.exact ((Set.mem_toFinset.mp h1).trans
                (Set.mem_toFinset.mp h2).symm))
        _ = ((Q'f.card : ℝ) ^ 2) * Real.exp (-α) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, sq]
        _ ≤ (Nat.card V : ℝ) ^ 2 * Real.exp (-α) := by
            have hc : (Q'f.card : ℝ) ≤ (Nat.card V : ℝ) := by
              rw [Nat.card_eq_fintype_card]; exact_mod_cast Finset.card_le_univ Q'f
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (Real.exp_nonneg _)
    calc (rstMeasure μ).real (badAt i)
        ≤ (rstMeasure μ).real (badCross i ∪ (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2) ∪
            (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2)) :=
          measureReal_mono (hbadAt_sub i) (measure_ne_top (rstMeasure μ) _)
      _ ≤ (rstMeasure μ).real (badCross i ∪ (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2)) +
            (rstMeasure μ).real (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2) :=
          measureReal_union_le _ _
      _ ≤ (rstMeasure μ).real (badCross i) +
            (rstMeasure μ).real (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2) +
            (rstMeasure μ).real (⋃ p ∈ Q'f ×ˢ Q'f, badLeg2 i p.1 p.2) := by
          linarith [measureReal_union_le (μ := rstMeasure μ) (badCross i)
            (⋃ p ∈ Qf ×ˢ Qf, badLeg1 i p.1 p.2)]
      _ ≤ (1 + 2 * (Nat.card V : ℝ) ^ 2) * Real.exp (-α) := by linarith
  have hcompl_eq : {𝒢 : TemporalGraph V | ∀ i < m ^ 2, ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp,
      reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)}ᶜ =
      ⋃ i ∈ Finset.range (m ^ 2), badAt i := by
    ext 𝒢
    simp [badAt]
  have hmeas_good : MeasurableSet {𝒢 : TemporalGraph V |
      ∀ i < m ^ 2, ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp,
        reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)} := by
    refine measurableSet_of_prefix' (m ^ 2 + W_cross) fun G₁ G₂ h ↦ ?_
    refine forall₂_congr fun i hi ↦ forall₂_congr fun q_s _ ↦ forall₂_congr fun q_t' _ ↦ ?_
    simp only [reachTimeFrom_le_natCast_iff]
    exact reachableIn_congr_prefix (fun s hs ↦ by
      simp only [shift_apply]
      exact h (i + s) (by omega)) q_s q_t'
  have hn_pos : (1 : ℝ) ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos (α := V)
  have hm_le_n2 : (m : ℝ) ≤ (Nat.card V : ℝ) ^ 2 := by
    let c : ℕ := Fintype.card V
    have hc_pos : 1 ≤ c := Fintype.card_pos (α := V)
    have hcard_e : G.edgeFinset.card ≤ c ^ 2 := by
      have hsub : G.edgeFinset ⊆ (Finset.univ : Finset (Sym2 V)) := Finset.subset_univ _
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ, Sym2.card, Nat.choose_two_right] at h1
      have h2 : (c + 1) * c / 2 ≤ c ^ 2 :=
        Nat.div_le_of_le_mul (by nlinarith)
      exact h1.trans h2
    have hncard : m = G.edgeFinset.card := by
      rw [← hm_eq, Set.ncard_eq_toFinset_card' G.edgeSet]; rfl
    rw [Nat.card_eq_fintype_card, hncard]
    exact_mod_cast hcard_e
  have hbad_total :
      (rstMeasure μ).real (⋃ i ∈ Finset.range (m ^ 2), badAt i) ≤
        3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) := by
    calc (rstMeasure μ).real (⋃ i ∈ Finset.range (m ^ 2), badAt i)
        ≤ ∑ i ∈ Finset.range (m ^ 2), (rstMeasure μ).real (badAt i) :=
          measureReal_biUnion_finset_le (Finset.range (m ^ 2)) badAt
      _ ≤ ∑ _i ∈ Finset.range (m ^ 2), ((1 + 2 * (Nat.card V : ℝ) ^ 2) * Real.exp (-α)) :=
          Finset.sum_le_sum fun i _ ↦ hbadAt_prob i
      _ = ((m : ℝ) ^ 2) * (1 + 2 * (Nat.card V : ℝ) ^ 2) * Real.exp (-α) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
      _ ≤ ((Nat.card V : ℝ) ^ 2) ^ 2 * (3 * (Nat.card V : ℝ) ^ 2) * Real.exp (-α) := by
          have hexp_nn : 0 ≤ Real.exp (-α) := Real.exp_nonneg _
          have h1 : (m : ℝ) ^ 2 ≤ ((Nat.card V : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_n2 2
          have h2 : 1 + 2 * (Nat.card V : ℝ) ^ 2 ≤ 3 * (Nat.card V : ℝ) ^ 2 := by nlinarith
          have h3 : ((m : ℝ) ^ 2) * (1 + 2 * (Nat.card V : ℝ) ^ 2) ≤
              ((Nat.card V : ℝ) ^ 2) ^ 2 * (3 * (Nat.card V : ℝ) ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right h3 hexp_nn
      _ = 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) := by ring
  rw [← hcompl_eq, probReal_compl_eq _ hmeas_good] at hbad_total
  linarith

/-- **Claim `clm:fastcrossing` (Between fast components)**: for any nonempty bipartition `(A, B)`
of the connected components of `F_fast` and `m ≥ 100^12`, there exist `Q ∈ A` and `Q' ∈ B` such
that starting from every time step `i < m²`, every vertex of `Q` reaches every vertex of `Q'`
within `⌊11m / α⌋₊` steps with probability at least `1 - 3 n⁶ exp(-α)`. -/
theorem exists_fast_crossing_pair {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {G F_fast : SimpleGraph V} (hG_conn : G.Connected) (hF_acyclic : F_fast.IsAcyclic)
    (hμ : μ {F | F ≤ G ∧ F.IsTree}ᶜ = 0)
    {m : ℕ} (hm : 100 ^ 12 ≤ m) (hm_eq : G.edgeSet.ncard = m)
    (hF_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e)
    (hF_weight : ∀ e ∈ F_fast.edgeSet,
      edgeWeight μ e ≤ 4 * (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2)
    (hF_diam : ∀ u v : V, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)))
    (hF_comps : (Nat.card F_fast.ConnectedComponent : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 + 1 + 12 * ((m : ℝ) ^ ((1 : ℝ) / 4)))
    {A B : Set F_fast.ConnectedComponent} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Set.univ) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    let W_cross : ℕ := ⌊11 * (m : ℝ) / α⌋₊
    ∃ Q ∈ A, ∃ Q' ∈ B,
      1 - 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤
        (rstMeasure μ).real {𝒢 | ∀ i < m ^ 2, ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp,
          reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)} := by
  rcases exists_heavy_crossEvent μ hμ hm hF_comps hA hB hAB_disj hAB_univ with
    ⟨Q, hQ, Q', hQ', hQQ'⟩
  exact ⟨Q, hQ, Q', hQ', prob_fast_crossing_of_heavy_crossEvent μ hG_conn hF_acyclic hm hm_eq
    hF_prob hF_weight hF_diam hQQ'⟩

/-- Bidirectional corollary of `exists_fast_crossing_pair`: there exist `Q ∈ A` and `Q' ∈ B`
crossing in both directions within `⌊11m / α⌋₊` steps from every start time `i < m²` with
probability at least `1 - 6 n⁶ exp(-α)`. -/
theorem exists_fast_crossing_pair_symm {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {G F_fast : SimpleGraph V} (hG_conn : G.Connected) (hF_acyclic : F_fast.IsAcyclic)
    (hμ : μ {F | F ≤ G ∧ F.IsTree}ᶜ = 0)
    {m : ℕ} (hm : 100 ^ 12 ≤ m) (hm_eq : G.edgeSet.ncard = m)
    (hF_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e)
    (hF_weight : ∀ e ∈ F_fast.edgeSet,
      edgeWeight μ e ≤ 4 * (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2)
    (hF_diam : ∀ u v : V, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)))
    (hF_comps : (Nat.card F_fast.ConnectedComponent : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 + 1 + 12 * ((m : ℝ) ^ ((1 : ℝ) / 4)))
    {A B : Set F_fast.ConnectedComponent} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Set.univ) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    let W_cross : ℕ := ⌊11 * (m : ℝ) / α⌋₊
    ∃ Q ∈ A, ∃ Q' ∈ B,
      1 - 6 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤
        (rstMeasure μ).real {𝒢 | ∀ i < m ^ 2,
          (∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp, reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)) ∧
          (∀ q_t' ∈ Q'.supp, ∀ q_s ∈ Q.supp, reachTimeFrom 𝒢 i q_t' q_s ≤ (W_cross : ℕ∞))} := by
  intro α W_cross
  rcases exists_heavy_crossEvent μ hμ hm hF_comps hA hB hAB_disj hAB_univ with
    ⟨Q, hQ, Q', hQ', hQQ'⟩
  refine ⟨Q, hQ, Q', hQ', ?_⟩
  have h1 := prob_fast_crossing_of_heavy_crossEvent μ hG_conn hF_acyclic hm hm_eq
    hF_prob hF_weight hF_diam hQQ'
  have h2 := prob_fast_crossing_of_heavy_crossEvent μ hG_conn hF_acyclic hm hm_eq
    hF_prob hF_weight hF_diam (crossEvent_symm F_fast Q Q' ▸ hQQ')
  let E₁ : Set (TemporalGraph V) :=
    {𝒢 | ∀ i < m ^ 2, ∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp,
      reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)}
  let E₂ : Set (TemporalGraph V) :=
    {𝒢 | ∀ i < m ^ 2, ∀ q_t' ∈ Q'.supp, ∀ q_s ∈ Q.supp,
      reachTimeFrom 𝒢 i q_t' q_s ≤ (W_cross : ℕ∞)}
  change 1 - 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤ (rstMeasure μ).real E₁ at h1
  change 1 - 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤ (rstMeasure μ).real E₂ at h2
  have hmeas₁ : MeasurableSet E₁ := by
    refine measurableSet_of_prefix' (m ^ 2 + W_cross) fun G₁ G₂ h ↦ ?_
    refine forall₂_congr fun i hi ↦ forall₂_congr fun q_s _ ↦ forall₂_congr fun q_t' _ ↦ ?_
    simp only [reachTimeFrom_le_natCast_iff]
    exact reachableIn_congr_prefix (fun s hs ↦ by
      simp only [shift_apply]; exact h (i + s) (by omega)) q_s q_t'
  have hmeas₂ : MeasurableSet E₂ := by
    refine measurableSet_of_prefix' (m ^ 2 + W_cross) fun G₁ G₂ h ↦ ?_
    refine forall₂_congr fun i hi ↦ forall₂_congr fun q_t' _ ↦ forall₂_congr fun q_s _ ↦ ?_
    simp only [reachTimeFrom_le_natCast_iff]
    exact reachableIn_congr_prefix (fun s hs ↦ by
      simp only [shift_apply]; exact h (i + s) (by omega)) q_t' q_s
  have hcompl : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hunion : (rstMeasure μ).real (E₁ᶜ ∪ E₂ᶜ) ≤ 6 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) := by
    have hc1 : (rstMeasure μ).real E₁ᶜ ≤ 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) := by
      rw [probReal_compl_eq _ hmeas₁]; linarith
    have hc2 : (rstMeasure μ).real E₂ᶜ ≤ 3 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) := by
      rw [probReal_compl_eq _ hmeas₂]; linarith
    linarith [measureReal_union_le (μ := rstMeasure μ) E₁ᶜ E₂ᶜ]
  have hinter_eq : {𝒢 : TemporalGraph V | ∀ i < m ^ 2,
      (∀ q_s ∈ Q.supp, ∀ q_t' ∈ Q'.supp, reachTimeFrom 𝒢 i q_s q_t' ≤ (W_cross : ℕ∞)) ∧
      (∀ q_t' ∈ Q'.supp, ∀ q_s ∈ Q.supp, reachTimeFrom 𝒢 i q_t' q_s ≤ (W_cross : ℕ∞))} =
      E₁ ∩ E₂ := by
    ext 𝒢
    simp only [E₁, E₂, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi q hq q' hq' ↦ (h i hi).1 q hq q' hq',
      fun i hi q' hq' q hq ↦ (h i hi).2 q' hq' q hq⟩,
      fun ⟨h₁, h₂⟩ i hi ↦ ⟨h₁ i hi, h₂ i hi⟩⟩
  have hfinal := probReal_compl_eq (rstMeasure μ) (hmeas₁.inter hmeas₂)
  rw [hcompl] at hfinal
  rw [hinter_eq]
  linarith

end Papers.arxiv_2508_03361

end
