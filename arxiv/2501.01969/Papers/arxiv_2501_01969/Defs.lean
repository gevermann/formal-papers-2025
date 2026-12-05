module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-!
# Perpetual Voting: Core Definitions and Conflict Numbers

Formalizes the perpetual approval voting game, dissatisfaction, subset and tuple conflict
numbers, strategies for the Decision Maker and the Adversary, and Lemma 1 (`lemma_numbers`)
from Alexander Kozachinskiy, Alexander Shen, and Tomasz Steifer,
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`, Section 2 and
Section 4).

## Main definitions

* `Papers.arxiv_2501_01969.Profile`: approval profile for `N` agents over `k` options.
* `Papers.arxiv_2501_01969.Play`: a `T`-round play consisting of approval profiles and choices.
* `Papers.arxiv_2501_01969.DMStrategy`: online strategy for the Decision Maker.
* `Papers.arxiv_2501_01969.AdvStrategy`: adaptive strategy for the Adversary.
* `Papers.arxiv_2501_01969.dissatisfaction`: number of rounds an agent disapproves the choice.
* `Papers.arxiv_2501_01969.conflictNumber`: subset conflict number of a profile sequence.
* `Papers.arxiv_2501_01969.tupleConflictNumber`: ordered `k`-tuple conflict number.

## Main results

* `Papers.arxiv_2501_01969.lemma_numbers`: the tuple conflict number of any play is at most
  its subset conflict number (`main.tex:538-544`, ).
* `Papers.arxiv_2501_01969.guaranteesDissatisfaction_iff_adv`: equivalence between oblivious
  valid profile sequences and adaptive valid adversary strategies.
-/

public section

namespace Papers.arxiv_2501_01969

/-- An approval profile for `N` agents over `k` options: `p i` is the set of options approved
by agent `i`. -/
abbrev Profile (k N : ℕ) : Type := Fin N → Finset (Fin k)

/-- The unanimous approval profile in which every agent approves every option. -/
@[expose] def allApprove (k N : ℕ) : Profile k N := fun _ ↦ Finset.univ

theorem allApprove_apply {k N : ℕ} (i : Fin N) : allApprove k N i = Finset.univ :=
  rfl

@[simp]
theorem mem_allApprove {k N : ℕ} (i : Fin N) (θ : Fin k) : θ ∈ allApprove k N i :=
  Finset.mem_univ θ

/-- A `T`-round play of perpetual voting with `k` options and `N` agents. -/
@[ext]
structure Play (k N T : ℕ) where
  /-- Approval profile presented by the Adversary in each round. -/
  profiles : Fin T → Profile k N
  /-- Option selected by the Decision Maker in each round. -/
  choices : Fin T → Fin k

/-- An online strategy for the Decision Maker: given the history of previous rounds (profiles and
chosen options) and the current round's profile, chooses an option in `Fin k`. -/
abbrev DMStrategy (k N : ℕ) : Type :=
  List (Profile k N × Fin k) → Profile k N → Fin k

/-- An adaptive strategy for the Adversary: given the list of options chosen by the Decision
Maker in previous rounds, outputs the approval profile for the next round. -/
abbrev AdvStrategy (k N : ℕ) : Type := List (Fin k) → Profile k N

/-- History of `(profile, choice)` pairs produced by playing `σ` against a fixed sequence of
profiles `S` for the first `t` rounds (`t ≤ T`). -/
def historyOfProfiles {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N) :
    (t : ℕ) → t ≤ T → List (Profile k N × Fin k)
  | 0, _ => []
  | t + 1, ht =>
      let hist := historyOfProfiles σ S t (Nat.le_of_succ_le ht)
      let p := S ⟨t, ht⟩
      hist ++ [(p, σ hist p)]

@[simp]
theorem historyOfProfiles_zero {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N)
    (ht : 0 ≤ T) :
    historyOfProfiles σ S 0 ht = [] := by
  rfl

theorem historyOfProfiles_succ {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N)
    (t : ℕ) (ht : t + 1 ≤ T) :
    historyOfProfiles σ S (t + 1) ht =
      historyOfProfiles σ S t (Nat.le_of_succ_le ht) ++
        [(S ⟨t, ht⟩, σ (historyOfProfiles σ S t (Nat.le_of_succ_le ht)) (S ⟨t, ht⟩))] := by
  rfl

@[simp]
theorem length_historyOfProfiles {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N)
    (t : ℕ) (ht : t ≤ T) :
    (historyOfProfiles σ S t ht).length = t := by
  induction t with
  | zero => simp [historyOfProfiles]
  | succ t ih => simp [historyOfProfiles, ih (Nat.le_of_succ_le ht)]

/-- The `T`-round play produced by Decision Maker strategy `σ` against profile sequence `S`. -/
def playOfProfiles {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N) : Play k N T where
  profiles := S
  choices r := σ (historyOfProfiles σ S r.val (Nat.le_of_lt r.isLt)) (S r)

@[simp]
theorem playOfProfiles_profiles {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N) :
    (playOfProfiles σ S).profiles = S := by
  rfl

theorem playOfProfiles_choices {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N)
    (r : Fin T) :
    (playOfProfiles σ S).choices r =
      σ (historyOfProfiles σ S r.val (Nat.le_of_lt r.isLt)) (S r) := by
  rfl

theorem historyOfProfiles_getElem {k N T : ℕ} (σ : DMStrategy k N) (S : Fin T → Profile k N)
    (t : ℕ) (ht : t ≤ T) (j : ℕ) (hj : j < (historyOfProfiles σ S t ht).length) :
    (historyOfProfiles σ S t ht)[j] =
      (S ⟨j, by rw [length_historyOfProfiles] at hj; omega⟩,
        (playOfProfiles σ S).choices ⟨j, by rw [length_historyOfProfiles] at hj; omega⟩) := by
  induction t with
  | zero => simp [historyOfProfiles] at hj
  | succ t ih =>
      have hlen : (historyOfProfiles σ S t (Nat.le_of_succ_le ht)).length = t :=
        length_historyOfProfiles σ S t (Nat.le_of_succ_le ht)
      have hj' : j < t + 1 := by simpa [length_historyOfProfiles] using hj
      simp only [historyOfProfiles]
      by_cases hlt : j < t
      · rw [List.getElem_append_left (by omega)]
        exact ih (Nat.le_of_succ_le ht) (by omega)
      · have hjeq : j = t := by omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simp [hlen, playOfProfiles_choices]

/-- History of `(profile, choice)` pairs produced by playing `σ` against adaptive Adversary
strategy `τ` for `t` rounds. -/
def historyOfStrategies {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N) :
    ℕ → List (Profile k N × Fin k)
  | 0 => []
  | t + 1 =>
      let hist := historyOfStrategies σ τ t
      let p := τ (hist.map Prod.snd)
      hist ++ [(p, σ hist p)]

@[simp]
theorem historyOfStrategies_zero {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N) :
    historyOfStrategies σ τ 0 = [] := by
  rfl

theorem historyOfStrategies_succ {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N) (t : ℕ) :
    historyOfStrategies σ τ (t + 1) =
      historyOfStrategies σ τ t ++
        [(τ ((historyOfStrategies σ τ t).map Prod.snd),
          σ (historyOfStrategies σ τ t) (τ ((historyOfStrategies σ τ t).map Prod.snd)))] := by
  rfl

@[simp]
theorem length_historyOfStrategies {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N) (t : ℕ) :
    (historyOfStrategies σ τ t).length = t := by
  induction t with
  | zero => simp [historyOfStrategies]
  | succ t ih => simp [historyOfStrategies, ih]

theorem historyOfStrategies_prefix {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    historyOfStrategies σ τ t₁ <+: historyOfStrategies σ τ t₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (List.prefix_append _ _)

/-- The `T`-round play produced by Decision Maker strategy `σ` against Adversary strategy `τ`. -/
def playOfStrategies {k N : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N) (T : ℕ) :
    Play k N T where
  profiles r := τ ((historyOfStrategies σ τ r.val).map Prod.snd)
  choices r :=
    σ (historyOfStrategies σ τ r.val) (τ ((historyOfStrategies σ τ r.val).map Prod.snd))

theorem historyOfStrategies_eq_historyOfProfiles {k N T : ℕ} (σ : DMStrategy k N)
    (τ : AdvStrategy k N) (t : ℕ) (ht : t ≤ T) :
    historyOfStrategies σ τ t =
      historyOfProfiles σ (playOfStrategies σ τ T).profiles t ht := by
  induction t with
  | zero => simp [historyOfStrategies, historyOfProfiles]
  | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hprof : (playOfStrategies σ τ T).profiles ⟨t, ht⟩ =
          τ ((historyOfStrategies σ τ t).map Prod.snd) := rfl
      rw [historyOfStrategies, historyOfProfiles, hprof, hprev]

theorem playOfStrategies_eq_playOfProfiles {k N T : ℕ} (σ : DMStrategy k N)
    (τ : AdvStrategy k N) :
    playOfStrategies σ τ T = playOfProfiles σ (playOfStrategies σ τ T).profiles := by
  ext r
  · rfl
  · simp only [playOfProfiles_choices]
    rw [← historyOfStrategies_eq_historyOfProfiles σ τ r.val (Nat.le_of_lt r.isLt)]
    rfl

/-- Profile sequence produced by an Adversary strategy `τ` against a fixed sequence of Decision
Maker choices `θ`. -/
def profilesOfAdv {k N T : ℕ} (τ : AdvStrategy k N) (θ : Fin T → Fin k) : Fin T → Profile k N :=
  fun r ↦ τ (List.ofFn fun j : Fin r.val ↦ θ ⟨j.val, lt_trans j.isLt r.isLt⟩)

theorem profilesOfAdv_apply {k N T : ℕ} (τ : AdvStrategy k N) (θ : Fin T → Fin k) (r : Fin T) :
    profilesOfAdv τ θ r =
      τ (List.ofFn fun j : Fin r.val ↦ θ ⟨j.val, lt_trans j.isLt r.isLt⟩) := by
  rfl

theorem map_snd_historyOfStrategies {k N T : ℕ} (σ : DMStrategy k N) (τ : AdvStrategy k N)
    (t : ℕ) (ht : t ≤ T) :
    (historyOfStrategies σ τ t).map Prod.snd =
      List.ofFn fun j : Fin t ↦ (playOfStrategies σ τ T).choices ⟨j.val, lt_of_lt_of_le j.isLt ht⟩
    := by
  induction t with
  | zero => simp [historyOfStrategies]
  | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      rw [historyOfStrategies, List.map_append, List.map_cons, List.map_nil,
        List.ofFn_succ', List.concat_eq_append]
      exact congrArg₂ (· ++ ·) hprev rfl

theorem playOfStrategies_profiles_eq_profilesOfAdv {k N T : ℕ} (σ : DMStrategy k N)
    (τ : AdvStrategy k N) :
    (playOfStrategies σ τ T).profiles = profilesOfAdv τ (playOfStrategies σ τ T).choices := by
  funext r
  change τ ((historyOfStrategies σ τ r.val).map Prod.snd) =
    τ (List.ofFn fun j : Fin r.val ↦
      (playOfStrategies σ τ T).choices ⟨j.val, lt_trans j.isLt r.isLt⟩)
  rw [map_snd_historyOfStrategies σ τ r.val (Nat.le_of_lt r.isLt)]

/-- The oblivious Adversary strategy playing a fixed profile sequence `S` for the first `T`
rounds and unanimous approval thereafter. -/
def obliviousAdv {k N T : ℕ} (S : Fin T → Profile k N) : AdvStrategy k N :=
  fun hist ↦ if h : hist.length < T then S ⟨hist.length, h⟩ else allApprove k N

@[simp]
theorem profilesOfAdv_obliviousAdv {k N T : ℕ} (S : Fin T → Profile k N) (θ : Fin T → Fin k) :
    profilesOfAdv (obliviousAdv S) θ = S := by
  funext r
  simp [profilesOfAdv, obliviousAdv, r.isLt]

@[simp]
theorem playOfStrategies_obliviousAdv {k N T : ℕ} (σ : DMStrategy k N)
    (S : Fin T → Profile k N) :
    playOfStrategies σ (obliviousAdv S) T = playOfProfiles σ S := by
  rw [playOfStrategies_eq_playOfProfiles, playOfStrategies_profiles_eq_profilesOfAdv,
    profilesOfAdv_obliviousAdv]

/-- Dissatisfaction of agent `i` in a play: number of rounds in which the chosen option is not
approved by agent `i` (`main.tex:254-257`). -/
def dissatisfaction {k N T : ℕ} (play : Play k N T) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun r : Fin T ↦ play.choices r ∉ play.profiles r i).card

theorem dissatisfaction_eq_card {k N T : ℕ} (play : Play k N T) (i : Fin N) :
    dissatisfaction play i =
      (Finset.univ.filter fun r : Fin T ↦ play.choices r ∉ play.profiles r i).card := by
  rfl

theorem dissatisfaction_le_rounds {k N T : ℕ} (play : Play k N T) (i : Fin N) :
    dissatisfaction play i ≤ T := by
  calc
    dissatisfaction play i ≤ (Finset.univ : Finset (Fin T)).card :=
      Finset.card_filter_le _ _
    _ = T := by simp

/-- Dissatisfaction of agent `i` accumulated over a history list `hist`. -/
def histDissatisfaction {k N : ℕ} (hist : List (Profile k N × Fin k)) (i : Fin N) : ℕ :=
  hist.countP fun rc ↦ decide (rc.2 ∉ rc.1 i)

@[simp]
theorem histDissatisfaction_nil {k N : ℕ} (i : Fin N) :
    histDissatisfaction (k := k) (N := N) [] i = 0 := by
  simp [histDissatisfaction]

@[simp]
theorem histDissatisfaction_append {k N : ℕ} (h₁ h₂ : List (Profile k N × Fin k)) (i : Fin N) :
    histDissatisfaction (h₁ ++ h₂) i =
      histDissatisfaction h₁ i + histDissatisfaction h₂ i :=
  List.countP_append

@[simp]
theorem histDissatisfaction_singleton {k N : ℕ} (p : Profile k N) (θ : Fin k) (i : Fin N) :
    histDissatisfaction [(p, θ)] i = if θ ∉ p i then 1 else 0 := by
  by_cases h : θ ∉ p i <;> simp [histDissatisfaction, h]

theorem histDissatisfaction_historyOfProfiles {k N T : ℕ} (σ : DMStrategy k N)
    (S : Fin T → Profile k N) (i : Fin N) :
    histDissatisfaction (historyOfProfiles σ S T le_rfl) i =
      dissatisfaction (playOfProfiles σ S) i := by
  have hgen : ∀ (t : ℕ) (ht : t ≤ T),
      histDissatisfaction (historyOfProfiles σ S t ht) i =
        (Finset.univ.filter fun r : Fin T ↦
          r.val < t ∧ (playOfProfiles σ S).choices r ∉ S r i).card := by
    intro t
    induction t with
    | zero =>
        intro ht
        simp [historyOfProfiles, histDissatisfaction]
    | succ t ih =>
        intro ht
        simp only [historyOfProfiles, histDissatisfaction_append, histDissatisfaction_singleton]
        rw [ih (Nat.le_of_succ_le ht)]
        have hch : σ (historyOfProfiles σ S t (Nat.le_of_succ_le ht)) (S ⟨t, ht⟩) =
            (playOfProfiles σ S).choices ⟨t, ht⟩ := rfl
        rw [hch]
        by_cases hmem : (playOfProfiles σ S).choices ⟨t, ht⟩ ∉ S ⟨t, ht⟩ i
        · have hsplit :
              (Finset.univ.filter fun r : Fin T ↦
                r.val < t + 1 ∧ (playOfProfiles σ S).choices r ∉ S r i) =
              (Finset.univ.filter fun r : Fin T ↦
                r.val < t ∧ (playOfProfiles σ S).choices r ∉ S r i) ∪ {⟨t, ht⟩} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hdis⟩
              by_cases hlt' : r.val < t
              · exact Or.inl ⟨hlt', hdis⟩
              · exact Or.inr (Fin.ext (show r.val = t by omega))
            · rintro (⟨hlt, hdis⟩ | rfl)
              · exact ⟨by omega, hdis⟩
              · exact ⟨Nat.lt_succ_self t, hmem⟩
          have hdisj : Disjoint
              (Finset.univ.filter fun r : Fin T ↦
                r.val < t ∧ (playOfProfiles σ S).choices r ∉ S r i)
              ({⟨t, ht⟩} : Finset (Fin T)) := by
            rw [Finset.disjoint_singleton_right]
            simp
          rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
          simp [hmem]
        · have hsplit :
              (Finset.univ.filter fun r : Fin T ↦
                r.val < t + 1 ∧ (playOfProfiles σ S).choices r ∉ S r i) =
              (Finset.univ.filter fun r : Fin T ↦
                r.val < t ∧ (playOfProfiles σ S).choices r ∉ S r i) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hdis⟩
              refine ⟨?_, hdis⟩
              by_contra hge
              have hr : r = ⟨t, ht⟩ := Fin.ext (show r.val = t by omega)
              exact hmem (hr ▸ hdis)
            · rintro ⟨hlt, hdis⟩
              exact ⟨by omega, hdis⟩
          rw [hsplit]
          simp [hmem]
  rw [hgen T le_rfl]
  unfold dissatisfaction
  congr 1
  ext r
  simp

/-- A subset `A` of agents is *in a conflict* in profile `p` if no option is approved by every
agent in `A` (`main.tex:269`). -/
@[expose] def InConflict {k N : ℕ} (p : Profile k N) (A : Finset (Fin N)) : Prop :=
  ∀ θ : Fin k, ∃ i ∈ A, θ ∉ p i

instance instDecidableInConflict {k N : ℕ} (p : Profile k N) (A : Finset (Fin N)) :
    Decidable (InConflict p A) := by
  unfold InConflict
  infer_instance

theorem inConflict_mono {k N : ℕ} {p : Profile k N} {A B : Finset (Fin N)}
    (hAB : A ⊆ B) (hA : InConflict p A) : InConflict p B := fun θ ↦
  let ⟨i, hi, hni⟩ := hA θ
  ⟨i, hAB hi, hni⟩

theorem not_inConflict_allApprove {k N : ℕ} (hk : 0 < k) (A : Finset (Fin N)) :
    ¬ InConflict (allApprove k N) A := by
  intro h
  obtain ⟨_, _, hni⟩ := h ⟨0, hk⟩
  exact hni (Finset.mem_univ _)

/-- Number of rounds in which subset `A` is in a conflict. -/
def conflictCount {k N T : ℕ} (S : Fin T → Profile k N) (A : Finset (Fin N)) : ℕ :=
  (Finset.univ.filter fun r : Fin T ↦ InConflict (S r) A).card

theorem conflictCount_eq_card {k N T : ℕ} (S : Fin T → Profile k N) (A : Finset (Fin N)) :
    conflictCount S A = (Finset.univ.filter fun r : Fin T ↦ InConflict (S r) A).card := by
  rfl

/-- The subset conflict number of a profile sequence `S`: the maximum of `conflictCount S A`
over all subsets `A ⊆ Fin N` of cardinality at most `k` (`main.tex:269`). -/
def conflictNumber {k N T : ℕ} (S : Fin T → Profile k N) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter (fun A ↦ A.card ≤ k)).sup (conflictCount S)

theorem conflictCount_le_conflictNumber {k N T : ℕ} (S : Fin T → Profile k N)
    {A : Finset (Fin N)} (hA : A.card ≤ k) :
    conflictCount S A ≤ conflictNumber S :=
  Finset.le_sup (f := conflictCount S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)

theorem conflictNumber_le_iff {k N T C : ℕ} {S : Fin T → Profile k N} :
    conflictNumber S ≤ C ↔ ∀ A : Finset (Fin N), A.card ≤ k → conflictCount S A ≤ C := by
  simp [conflictNumber]

/-- An ordered `k`-tuple `a : Fin k → Fin N` is *in a conflict* in profile `p` if agent `a θ`
disapproves option `θ` for every `θ : Fin k` (`main.tex:537`). -/
@[expose] def TupleInConflict {k N : ℕ} (p : Profile k N) (a : Fin k → Fin N) : Prop :=
  ∀ θ : Fin k, θ ∉ p (a θ)

theorem tupleInConflict_iff {k N : ℕ} {p : Profile k N} {a : Fin k → Fin N} :
    TupleInConflict p a ↔ ∀ θ : Fin k, θ ∉ p (a θ) :=
  Iff.rfl

instance instDecidableTupleInConflict {k N : ℕ} (p : Profile k N) (a : Fin k → Fin N) :
    Decidable (TupleInConflict p a) := by
  unfold TupleInConflict
  infer_instance

theorem inConflict_image_of_tupleInConflict {k N : ℕ} {p : Profile k N} {a : Fin k → Fin N}
    (h : TupleInConflict p a) :
    InConflict p (Finset.univ.image a) :=
  fun θ ↦ ⟨a θ, Finset.mem_image_of_mem a (Finset.mem_univ θ), h θ⟩

/-- Number of rounds in which the `k`-tuple `a` is in a conflict. -/
def tupleConflictCount {k N T : ℕ} (S : Fin T → Profile k N) (a : Fin k → Fin N) : ℕ :=
  (Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a).card

theorem tupleConflictCount_eq_card {k N T : ℕ} (S : Fin T → Profile k N) (a : Fin k → Fin N) :
    tupleConflictCount S a = (Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a).card := by
  rfl

/-- The tuple conflict number of a profile sequence `S`: the maximum of `tupleConflictCount S a`
over all `k`-tuples `a : Fin k → Fin N` (`main.tex:537`). -/
def tupleConflictNumber {k N T : ℕ} (S : Fin T → Profile k N) : ℕ :=
  (Finset.univ : Finset (Fin k → Fin N)).sup (tupleConflictCount S)

theorem tupleConflictCount_le_tupleConflictNumber {k N T : ℕ} (S : Fin T → Profile k N)
    (a : Fin k → Fin N) :
    tupleConflictCount S a ≤ tupleConflictNumber S :=
  Finset.le_sup (f := tupleConflictCount S) (Finset.mem_univ a)

theorem tupleConflictNumber_le_iff {k N T C : ℕ} {S : Fin T → Profile k N} :
    tupleConflictNumber S ≤ C ↔ ∀ a : Fin k → Fin N, tupleConflictCount S a ≤ C := by
  simp [tupleConflictNumber]

/-- **Lemma 1** (`main.tex:538-544`, ):
The tuple conflict number of any play is upper bounded by the subset conflict number of the
play. -/
theorem lemma_numbers {k N T : ℕ} (S : Fin T → Profile k N) :
    tupleConflictNumber S ≤ conflictNumber S := by
  rw [tupleConflictNumber_le_iff]
  intro a
  have hcard : (Finset.univ.image a).card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  have hsub :
      (Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a) ⊆
        (Finset.univ.filter fun r : Fin T ↦ InConflict (S r) (Finset.univ.image a)) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, inConflict_image_of_tupleInConflict hr.2⟩
  exact (Finset.card_le_card hsub).trans (conflictCount_le_conflictNumber S hcard)

/-- If a profile has no universally approved option, then there exists a `k`-tuple of agents in
a conflict in that profile. -/
theorem exists_tupleInConflict_of_not_universal {k N : ℕ} {p : Profile k N}
    (h : ∀ θ : Fin k, ∃ i : Fin N, θ ∉ p i) :
    ∃ a : Fin k → Fin N, TupleInConflict p a := by
  classical
  choose a ha using h
  exact ⟨a, ha⟩

/-- If `tupleConflictNumber S = 0`, then in every round some option is approved by all agents. -/
theorem exists_universal_of_tupleConflictNumber_zero {k N T : ℕ} {S : Fin T → Profile k N}
    (hC : tupleConflictNumber S = 0) (r : Fin T) :
    ∃ θ : Fin k, ∀ i : Fin N, θ ∈ S r i := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := exists_tupleInConflict_of_not_universal h
  have hpos : 0 < tupleConflictCount S a :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ha⟩⟩
  have hle : tupleConflictCount S a ≤ 0 := hC ▸ tupleConflictCount_le_tupleConflictNumber S a
  omega

/-- An Adversary strategy `τ` is valid for `C`-conflict perpetual voting over `T` rounds if it
keeps the subset conflict number at most `C` against every sequence of Decision Maker choices. -/
def IsValidAdvStrategy {k N : ℕ} (C T : ℕ) (τ : AdvStrategy k N) : Prop :=
  ∀ θ : Fin T → Fin k, conflictNumber (profilesOfAdv τ θ) ≤ C

theorem isValidAdvStrategy_iff {k N C T : ℕ} {τ : AdvStrategy k N} :
    IsValidAdvStrategy C T τ ↔ ∀ θ : Fin T → Fin k, conflictNumber (profilesOfAdv τ θ) ≤ C :=
  Iff.rfl

/-- An Adversary strategy `τ` is valid for tuple `C`-conflict perpetual voting over `T` rounds if
it keeps the tuple conflict number at most `C` against every sequence of Decision Maker
choices. -/
def IsValidTupleAdvStrategy {k N : ℕ} (C T : ℕ) (τ : AdvStrategy k N) : Prop :=
  ∀ θ : Fin T → Fin k, tupleConflictNumber (profilesOfAdv τ θ) ≤ C

theorem isValidTupleAdvStrategy_iff {k N C T : ℕ} {τ : AdvStrategy k N} :
    IsValidTupleAdvStrategy C T τ ↔
      ∀ θ : Fin T → Fin k, tupleConflictNumber (profilesOfAdv τ θ) ≤ C :=
  Iff.rfl

theorem isValidTupleAdvStrategy_of_isValidAdvStrategy {k N C T : ℕ} {τ : AdvStrategy k N}
    (h : IsValidAdvStrategy C T τ) : IsValidTupleAdvStrategy C T τ :=
  fun θ ↦ (lemma_numbers _).trans (h θ)

/-- Strategy `σ` guarantees dissatisfaction at most `B` in `C`-conflict perpetual voting with
`k` options, `N` agents, and `T` rounds. -/
def GuaranteesDissatisfaction {k N : ℕ} (σ : DMStrategy k N) (T C : ℕ) (B : ℝ) : Prop :=
  ∀ S : Fin T → Profile k N, conflictNumber S ≤ C →
    ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤ B

theorem guaranteesDissatisfaction_iff {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ} :
    GuaranteesDissatisfaction σ T C B ↔
      ∀ S : Fin T → Profile k N, conflictNumber S ≤ C →
        ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤ B :=
  Iff.rfl

/-- Strategy `σ` guarantees dissatisfaction strictly less than `B` in `C`-conflict perpetual
voting with `k` options, `N` agents, and `T` rounds. -/
def GuaranteesStrictDissatisfaction {k N : ℕ} (σ : DMStrategy k N) (T C : ℕ) (B : ℝ) : Prop :=
  ∀ S : Fin T → Profile k N, conflictNumber S ≤ C →
    ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) < B

theorem guaranteesStrictDissatisfaction_iff {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ} :
    GuaranteesStrictDissatisfaction σ T C B ↔
      ∀ S : Fin T → Profile k N, conflictNumber S ≤ C →
        ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) < B :=
  Iff.rfl

/-- Strategy `σ` guarantees dissatisfaction at most `B` in tuple `C`-conflict perpetual voting
with `k` options, `N` agents, and `T` rounds. -/
def TupleGuaranteesDissatisfaction {k N : ℕ} (σ : DMStrategy k N) (T C : ℕ) (B : ℝ) : Prop :=
  ∀ S : Fin T → Profile k N, tupleConflictNumber S ≤ C →
    ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤ B

theorem tupleGuaranteesDissatisfaction_iff {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ} :
    TupleGuaranteesDissatisfaction σ T C B ↔
      ∀ S : Fin T → Profile k N, tupleConflictNumber S ≤ C →
        ∀ i : Fin N, (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤ B :=
  Iff.rfl

theorem guaranteesDissatisfaction_of_tuple {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ}
    (h : TupleGuaranteesDissatisfaction σ T C B) :
    GuaranteesDissatisfaction σ T C B :=
  fun S hS ↦ h S ((lemma_numbers S).trans hS)

theorem guaranteesDissatisfaction_iff_adv {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ} :
    GuaranteesDissatisfaction σ T C B ↔
      ∀ τ : AdvStrategy k N, IsValidAdvStrategy C T τ →
        ∀ i : Fin N, (dissatisfaction (playOfStrategies σ τ T) i : ℝ) ≤ B := by
  constructor
  · intro h τ hτ i
    rw [playOfStrategies_eq_playOfProfiles]
    refine h _ ?_ i
    rw [playOfStrategies_profiles_eq_profilesOfAdv]
    exact hτ _
  · intro h S hS i
    have hvalid : IsValidAdvStrategy C T (obliviousAdv S) := by
      intro θ
      simpa using hS
    simpa [playOfStrategies_obliviousAdv] using h (obliviousAdv S) hvalid i

theorem guaranteesStrictDissatisfaction_iff_adv {k N T C : ℕ} {σ : DMStrategy k N} {B : ℝ} :
    GuaranteesStrictDissatisfaction σ T C B ↔
      ∀ τ : AdvStrategy k N, IsValidAdvStrategy C T τ →
        ∀ i : Fin N, (dissatisfaction (playOfStrategies σ τ T) i : ℝ) < B := by
  constructor
  · intro h τ hτ i
    rw [playOfStrategies_eq_playOfProfiles]
    refine h _ ?_ i
    rw [playOfStrategies_profiles_eq_profilesOfAdv]
    exact hτ _
  · intro h S hS i
    have hvalid : IsValidAdvStrategy C T (obliviousAdv S) := by
      intro θ
      simpa using hS
    simpa [playOfStrategies_obliviousAdv] using h (obliviousAdv S) hvalid i

/-- When `C = 0`, choosing an option approved by all agents whenever one exists guarantees zero
dissatisfaction in tuple `0`-conflict (and hence `0`-conflict) perpetual voting. -/
theorem exists_strategy_zero_conflict {k N T : ℕ} (hk : 0 < k) :
    ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T 0 0 := by
  classical
  refine ⟨fun _ p ↦ if h : ∃ θ : Fin k, ∀ i : Fin N, θ ∈ p i then h.choose else ⟨0, hk⟩, ?_⟩
  intro S hS i
  have hzero : tupleConflictNumber S = 0 := Nat.eq_zero_of_le_zero hS
  suffices dissatisfaction (playOfProfiles
      (fun _ p ↦ if h : ∃ θ : Fin k, ∀ i : Fin N, θ ∈ p i then h.choose else ⟨0, hk⟩) S) i = 0 by
    simp [this]
  unfold dissatisfaction
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  simp only [playOfProfiles_choices, not_not]
  have hex := exists_universal_of_tupleConflictNumber_zero hzero r
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec i

end Papers.arxiv_2501_01969
