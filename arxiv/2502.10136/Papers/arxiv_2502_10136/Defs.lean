module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CopNumber
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice

/-!
# Radius Capture Number: Core Definitions, Strategy Invariants, and Retracts

Formalizes the cop and robber game with radius of capture $k$ (`\mathcal{CWRC}(k)`), the radius
capture number $\mathrm{rc}(G)$, basic invariants and robber evasion principles, and the retract
monotonicity theorem from Sections 1 and 2 of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej
Taranenko, *The radius capture number* (`arXiv:2502.10136`).

## Main declarations

* `Papers.arxiv_2502_10136.CopTurnRadiusCaptures`: inductive winning condition from a cop-to-move
  state `(c, r)` in the radius-$k$ cop and robber game on `G`.
* `Papers.arxiv_2502_10136.CopTurnRadiusCapturesIn`: bounded-horizon capture predicate and its
  equivalence `Papers.arxiv_2502_10136.copTurnRadiusCaptures_iff_exists_in` on finite graphs.
* `Papers.arxiv_2502_10136.IsRadiusCaptureWin`: membership $G \in \mathcal{CWRC}(k)$.
* `Papers.arxiv_2502_10136.radiusCaptureNumber`: the radius capture number
  $\mathrm{rc}(G) : \mathbb{N}\infty$.
* `Papers.arxiv_2502_10136.not_copTurnRadiusCaptures_of_invariant` and
  `Papers.arxiv_2502_10136.not_isRadiusCaptureWin_of_invariant`: general state-invariant robber
  evasion principles.
* `Papers.arxiv_2502_10136.IsRetractOf`, `Papers.arxiv_2502_10136.IsRetractOf.edist_retract_le`,
  `Papers.arxiv_2502_10136.IsRetractOf.dist_retract_le`,
  `Papers.arxiv_2502_10136.IsRetractOf.edist_eq`,
  `Papers.arxiv_2502_10136.IsRetractOf.dist_eq`: Remark establishing
  distance contraction and isometricity of graph retracts.
* `Papers.arxiv_2502_10136.IsRetractOf.isRadiusCaptureWin` and
  `Papers.arxiv_2502_10136.IsRetractOf.radiusCaptureNumber_le`: Theorem
  proving $\mathrm{rc}(H) \le \mathrm{rc}(G)$ for every retract $H$ of $G$.

## Source correspondence

* Section 1 (Introduction, `main.tex`, lines 89–98):
  `IsRadiusCaptureWin`, `radiusCaptureNumber`, `radiusCaptureNumber_top`,
  `not_isRadiusCaptureWin_of_not_connected`, `radiusCaptureNumber_eq_top_of_not_connected`.
* Section 2 (Preliminaries, lines 99–122):
  * Remark: `IsRetractOf.edist_retract_le`,
    `IsRetractOf.dist_retract_le`, `IsRetractOf.edist_eq`, `IsRetractOf.dist_eq`.
  * Theorem: `IsRetractOf.isRadiusCaptureWin`,
    `IsRetractOf.radiusCaptureNumber_le`.

## Formalization Notes

None.
-/

public section

open SimpleGraph Function

namespace Papers.arxiv_2502_10136

/-! ### 1. Radius-$k$ Cops and Robbers Game and Radius Capture Number -/

section GameDefinitions

variable {V W : Type*}

/-- Inductive winning condition for the cop in the radius-`k` cop and robber game on `G` starting
from a cop-to-move configuration `(c, r)`:
* `caught`: the cop is already within extended graph distance `k` of the robber (`G.edist c r ≤ k`).
* `copWin`: the cop makes a legal step-or-stay move `c → c'` and immediately reaches
  `G.edist c' r ≤ k`.
* `step`: the cop makes a legal step-or-stay move `c → c'`, and for every legal step-or-stay
  response `r → r'` of the robber, the cop inductively wins from `(c', r')`. -/
inductive CopTurnRadiusCaptures (G : SimpleGraph V) (k : ℕ) : V → V → Prop
  | caught {c r : V} (h : G.edist c r ≤ k) : CopTurnRadiusCaptures G k c r
  | copWin {c r c' : V} (hc' : G.IsStepOrStay c c') (h : G.edist c' r ≤ k) :
      CopTurnRadiusCaptures G k c r
  | step {c r c' : V} (hc' : G.IsStepOrStay c c')
      (hnext : ∀ r' : V, G.IsStepOrStay r r' → CopTurnRadiusCaptures G k c' r') :
      CopTurnRadiusCaptures G k c r

/-- Choice-free constructor for `CopTurnRadiusCaptures` when a single cop move `c'` captures
regardless of the robber's response. -/
theorem CopTurnRadiusCaptures.of_step {G : SimpleGraph V} {k : ℕ} {c r c' : V}
    (hc' : G.IsStepOrStay c c')
    (hnext : ∀ r' : V, G.IsStepOrStay r r' → CopTurnRadiusCaptures G k c' r') :
    CopTurnRadiusCaptures G k c r :=
  .step hc' hnext

/-- `CopTurnRadiusCaptures` is monotone in the capture radius `k`. -/
theorem CopTurnRadiusCaptures.mono_radius {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {c r : V} (h : CopTurnRadiusCaptures G k₁ c r) : CopTurnRadiusCaptures G k₂ c r := by
  have hk' : (k₁ : ℕ∞) ≤ (k₂ : ℕ∞) := Nat.cast_le.mpr hk
  induction h with
  | caught hd => exact .caught (hd.trans hk')
  | copWin hc' hd => exact .copWin hc' (hd.trans hk')
  | step hc' _ ih => exact .step hc' ih

/-- Graph isomorphisms preserve and reflect `CopTurnRadiusCaptures`. -/
theorem Iso.copTurnRadiusCaptures_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c r : V} :
    CopTurnRadiusCaptures H k (φ c) (φ r) ↔ CopTurnRadiusCaptures G k c r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · suffices ∀ cH rH : W, CopTurnRadiusCaptures H k cH rH →
        ∀ c r : V, φ c = cH → φ r = rH → CopTurnRadiusCaptures G k c r from
      this (φ c) (φ r) h c r rfl rfl
    intro cH rH hH
    induction hH with
    | @caught cH rH hd =>
      intro c r hc hr
      subst hc hr
      exact .caught (by rwa [← φ.edist_eq])
    | @copWin cH rH cH' hc' hd =>
      intro c r hc hr
      subst hc hr
      refine .copWin (c' := φ.symm cH') ((SimpleGraph.Iso.isStepOrStay_iff φ).mp ?_) ?_
      · simpa using hc'
      · simpa [← φ.edist_eq] using hd
    | @step cH rH cH' hc' _ ih =>
      intro c r hc hr
      subst hc hr
      refine .step (c' := φ.symm cH')
        ((SimpleGraph.Iso.isStepOrStay_iff φ).mp (by simpa using hc')) fun r' hr' ↦ ?_
      exact ih (φ r') ((SimpleGraph.Iso.isStepOrStay_iff φ).mpr hr') (φ.symm cH') r'
        (φ.apply_symm_apply cH') rfl
  · induction h with
    | caught hd => exact .caught (by simpa [φ.edist_eq] using hd)
    | copWin hc' hd =>
      exact .copWin ((SimpleGraph.Iso.isStepOrStay_iff φ).mpr hc')
        (by simpa [φ.edist_eq] using hd)
    | @step _ r c' hc' _ ih =>
      refine .step ((SimpleGraph.Iso.isStepOrStay_iff φ).mpr hc') fun r' hr' ↦ ?_
      have hstep : G.IsStepOrStay r (φ.symm r') := by
        simpa using (SimpleGraph.Iso.isStepOrStay_iff φ.symm).mpr hr'
      simpa using ih (φ.symm r') hstep

/-- Finite-horizon capture predicate `CopTurnRadiusCapturesIn G k t c r`: the cop forces capture
within radius `k` in at most `t` cop moves from `(c, r)`. -/
@[expose]
def CopTurnRadiusCapturesIn (G : SimpleGraph V) (k : ℕ) : ℕ → V → V → Prop
  | 0, c, r => G.edist c r ≤ k
  | t + 1, c, r =>
      G.edist c r ≤ k ∨
        ∃ c' : V, G.IsStepOrStay c c' ∧
          (G.edist c' r ≤ k ∨ ∀ r' : V, G.IsStepOrStay r r' → CopTurnRadiusCapturesIn G k t c' r')

@[simp]
theorem copTurnRadiusCapturesIn_zero_iff {G : SimpleGraph V} {k : ℕ} {c r : V} :
    CopTurnRadiusCapturesIn G k 0 c r ↔ G.edist c r ≤ k := Iff.rfl

@[simp]
theorem copTurnRadiusCapturesIn_succ_iff {G : SimpleGraph V} {k t : ℕ} {c r : V} :
    CopTurnRadiusCapturesIn G k (t + 1) c r ↔
      G.edist c r ≤ k ∨
        ∃ c' : V, G.IsStepOrStay c c' ∧
          (G.edist c' r ≤ k ∨
            ∀ r' : V, G.IsStepOrStay r r' → CopTurnRadiusCapturesIn G k t c' r') := Iff.rfl

private lemma copTurnRadiusCapturesIn_succ {G : SimpleGraph V} {k t : ℕ} {c r : V}
    (h : CopTurnRadiusCapturesIn G k t c r) : CopTurnRadiusCapturesIn G k (t + 1) c r := by
  induction t generalizing c r with
  | zero => exact Or.inl h
  | succ t ih =>
    rcases h with hd | ⟨c', hc', hd' | hall⟩
    · exact Or.inl hd
    · exact Or.inr ⟨c', hc', Or.inl hd'⟩
    · exact Or.inr ⟨c', hc', Or.inr fun r' hr' ↦ ih (hall r' hr')⟩

/-- Monotonicity of `CopTurnRadiusCapturesIn` in the time horizon `t`. -/
theorem CopTurnRadiusCapturesIn.mono_time {G : SimpleGraph V} {k t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {c r : V} (h : CopTurnRadiusCapturesIn G k t₁ c r) : CopTurnRadiusCapturesIn G k t₂ c r := by
  induction ht with
  | refl => exact h
  | step _ ih => exact copTurnRadiusCapturesIn_succ ih

/-- Bounded-horizon capture implies inductive capture `CopTurnRadiusCaptures`. -/
theorem CopTurnRadiusCapturesIn.to_copTurnRadiusCaptures {G : SimpleGraph V} {k t : ℕ}
    {c r : V} (h : CopTurnRadiusCapturesIn G k t c r) : CopTurnRadiusCaptures G k c r := by
  induction t generalizing c r with
  | zero => exact .caught h
  | succ t ih =>
    rcases h with hd | ⟨c', hc', hd' | hall⟩
    · exact .caught hd
    · exact .copWin hc' hd'
    · exact .step hc' fun r' hr' ↦ ih (hall r' hr')

/-- On finite graphs, inductive capture `CopTurnRadiusCaptures` is equivalent to bounded-horizon
capture `CopTurnRadiusCapturesIn`. -/
theorem copTurnRadiusCaptures_iff_exists_in [Finite V] {G : SimpleGraph V} {k : ℕ} {c r : V} :
    CopTurnRadiusCaptures G k c r ↔ ∃ t : ℕ, CopTurnRadiusCapturesIn G k t c r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, ht⟩ ↦ ht.to_copTurnRadiusCaptures⟩
  induction h with
  | caught hd => exact ⟨0, hd⟩
  | copWin hc' hd => exact ⟨1, Or.inr ⟨_, hc', Or.inl hd⟩⟩
  | @step c r c' hc' _ ih =>
    classical
    let s : Finset V := Set.Finite.toFinset (Set.toFinite {r' : V | G.IsStepOrStay r r'})
    let f : V → ℕ := fun r' ↦ if hr' : G.IsStepOrStay r r' then (ih r' hr').choose else 0
    let T : ℕ := s.sup f
    refine ⟨T + 1, Or.inr ⟨c', hc', Or.inr fun r' hr' ↦ ?_⟩⟩
    have hrs : r' ∈ s := (Set.Finite.mem_toFinset _).mpr hr'
    have hle : (ih r' hr').choose ≤ T := by
      have h1 : f r' ≤ T := Finset.le_sup (f := f) hrs
      dsimp only [f] at h1
      simpa only [hr', ↓reduceDIte] using h1
    exact (ih r' hr').choose_spec.mono_time hle

/-- `IsRadiusCaptureWin G k` ($G \in \mathcal{CWRC}(k)$): the cop has a winning strategy in the
cop and robber game with radius of capture `k` on `G`. -/
@[expose]
def IsRadiusCaptureWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c₁ : V, ∀ r₁ : V, CopTurnRadiusCaptures G k c₁ r₁

/-- Definitional expansion of `IsRadiusCaptureWin`. -/
theorem isRadiusCaptureWin_def (G : SimpleGraph V) (k : ℕ) :
    IsRadiusCaptureWin G k = ∃ c₁ : V, ∀ r₁ : V, CopTurnRadiusCaptures G k c₁ r₁ := rfl

/-- Logical characterization of `IsRadiusCaptureWin`. -/
@[simp, grind =]
theorem isRadiusCaptureWin_iff {G : SimpleGraph V} {k : ℕ} :
    IsRadiusCaptureWin G k ↔ ∃ c₁ : V, ∀ r₁ : V, CopTurnRadiusCaptures G k c₁ r₁ := Iff.rfl

/-- `IsRadiusCaptureWin` is monotone in the capture radius `k`. -/
theorem IsRadiusCaptureWin.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsRadiusCaptureWin G k₁) : IsRadiusCaptureWin G k₂ :=
  let ⟨c₁, hc₁⟩ := h
  ⟨c₁, fun r₁ ↦ (hc₁ r₁).mono_radius hk⟩

/-- Graph isomorphisms preserve and reflect `IsRadiusCaptureWin`. -/
theorem Iso.isRadiusCaptureWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} : IsRadiusCaptureWin G k ↔ IsRadiusCaptureWin H k := by
  refine ⟨fun ⟨c₁, hc₁⟩ ↦ ⟨φ c₁, fun r₁ ↦ ?_⟩, fun ⟨c₁, hc₁⟩ ↦ ⟨φ.symm c₁, fun r₁ ↦ ?_⟩⟩
  · simpa using (Iso.copTurnRadiusCaptures_iff φ).mpr (hc₁ (φ.symm r₁))
  · exact (Iso.copTurnRadiusCaptures_iff φ).mp (by simpa using hc₁ (φ r₁))

/-- The **radius capture number** $\mathrm{rc}(G) : \mathbb{N}\infty$ of a simple graph `G`,
defined as the infimum of all `k : ℕ` such that `IsRadiusCaptureWin G k`, and `⊤` when no such
`k` exists (for instance when `G` is empty or disconnected). -/
@[expose]
noncomputable def radiusCaptureNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, IsRadiusCaptureWin G k ∧ (k : ℕ∞) = n}

/-- Definitional expansion of `radiusCaptureNumber`. -/
theorem radiusCaptureNumber_def (G : SimpleGraph V) :
    radiusCaptureNumber G = sInf {n : ℕ∞ | ∃ k : ℕ, IsRadiusCaptureWin G k ∧ (k : ℕ∞) = n} := rfl

/-- `radiusCaptureNumber G ≤ k` whenever `IsRadiusCaptureWin G k`. -/
theorem radiusCaptureNumber_le_of_isRadiusCaptureWin {G : SimpleGraph V} {k : ℕ}
    (h : IsRadiusCaptureWin G k) : radiusCaptureNumber G ≤ k :=
  sInf_le ⟨k, h, rfl⟩

/-- `radiusCaptureNumber G ≤ k` iff `IsRadiusCaptureWin G k`. -/
theorem radiusCaptureNumber_le_iff {G : SimpleGraph V} {k : ℕ} :
    radiusCaptureNumber G ≤ k ↔ IsRadiusCaptureWin G k := by
  refine ⟨fun hle ↦ ?_, radiusCaptureNumber_le_of_isRadiusCaptureWin⟩
  by_contra hnot
  have hmem : ∀ n ∈ {n : ℕ∞ | ∃ m : ℕ, IsRadiusCaptureWin G m ∧ (m : ℕ∞) = n},
      ((k + 1 : ℕ) : ℕ∞) ≤ n := by
    rintro n ⟨m, hm, rfl⟩
    have hlt : k < m := lt_of_not_ge fun hmk ↦ hnot (hm.mono hmk)
    exact Nat.cast_le.mpr hlt
  have hle' : ((k + 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G := le_sInf hmem
  have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hle'.trans hle
  exact absurd (Nat.cast_le.mp hcontra) (by omega)

/-- `(k : ℕ∞) < radiusCaptureNumber G` iff `¬ IsRadiusCaptureWin G k`. -/
theorem lt_radiusCaptureNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) < radiusCaptureNumber G ↔ ¬ IsRadiusCaptureWin G k := by
  rw [lt_iff_not_ge, radiusCaptureNumber_le_iff]

/-- `((k + 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G` iff `¬ IsRadiusCaptureWin G k`. -/
theorem succ_le_radiusCaptureNumber_iff {G : SimpleGraph V} {k : ℕ} :
    ((k + 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G ↔ ¬ IsRadiusCaptureWin G k := by
  rw [← lt_radiusCaptureNumber_iff]
  simp only [Nat.cast_add, Nat.cast_one]
  exact ENat.add_one_le_iff (by simp)

/-- Lower bound criterion for `radiusCaptureNumber`: if `k = 0` or `¬ IsRadiusCaptureWin G (k - 1)`,
then `(k : ℕ∞) ≤ radiusCaptureNumber G`. -/
theorem le_radiusCaptureNumber_of_not_win {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k → ¬ IsRadiusCaptureWin G (k - 1)) : (k : ℕ∞) ≤ radiusCaptureNumber G := by
  cases k with
  | zero => simp
  | succ m => exact succ_le_radiusCaptureNumber_iff.mpr (hk (Nat.succ_pos m))

/-- Exact characterization `radiusCaptureNumber G = k`. -/
theorem radiusCaptureNumber_eq_natCast_iff {G : SimpleGraph V} {k : ℕ} :
    radiusCaptureNumber G = k ↔
      IsRadiusCaptureWin G k ∧ (0 < k → ¬ IsRadiusCaptureWin G (k - 1)) := by
  refine ⟨fun h ↦ ⟨?_, fun hk hwin ↦ ?_⟩, fun ⟨hwin, hnot⟩ ↦ ?_⟩
  · rw [← radiusCaptureNumber_le_iff, h]
  · have hle : radiusCaptureNumber G ≤ ((k - 1 : ℕ) : ℕ∞) :=
      radiusCaptureNumber_le_of_isRadiusCaptureWin hwin
    rw [h, Nat.cast_le] at hle
    omega
  · exact le_antisymm (radiusCaptureNumber_le_of_isRadiusCaptureWin hwin)
      (le_radiusCaptureNumber_of_not_win hnot)

/-- `radiusCaptureNumber G = ⊤` iff `IsRadiusCaptureWin G k` fails for every `k : ℕ`. -/
theorem radiusCaptureNumber_eq_top_iff (G : SimpleGraph V) :
    radiusCaptureNumber G = ⊤ ↔ ∀ k : ℕ, ¬ IsRadiusCaptureWin G k := by
  refine ⟨fun htop k hk ↦ ?_, fun hall ↦ ?_⟩
  · have hle := radiusCaptureNumber_le_of_isRadiusCaptureWin hk
    rw [htop] at hle
    simp at hle
  · rw [radiusCaptureNumber_def]
    have hempty : {n : ℕ∞ | ∃ k : ℕ, IsRadiusCaptureWin G k ∧ (k : ℕ∞) = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k hk _
      exact hall k hk
    rw [hempty, sInf_empty]

/-- If `radiusCaptureNumber G ≠ ⊤`, then `IsRadiusCaptureWin G (radiusCaptureNumber G).toNat`
holds. -/
theorem isRadiusCaptureWin_toNat {G : SimpleGraph V} (hne : radiusCaptureNumber G ≠ ⊤) :
    IsRadiusCaptureWin G (radiusCaptureNumber G).toNat := by
  rw [← radiusCaptureNumber_le_iff, ENat.natCast_toNat hne]

/-- Graph isomorphisms preserve `radiusCaptureNumber`. -/
theorem Iso.radiusCaptureNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    radiusCaptureNumber G = radiusCaptureNumber H := by
  simp only [radiusCaptureNumber_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Iso.isRadiusCaptureWin_iff φ]

end GameDefinitions

/-! ### 2. Robber Evasion Principles, Disconnected Graphs, and Complete Graphs -/

section EvasionAndBaseCases

variable {V : Type*}

/-- State-invariant robber evasion principle: if `I : V → V → Prop` holds at `(c, r)`, implies
`¬ G.edist c r ≤ k`, and allows the robber to restore `I` after every step-or-stay cop move, then
`¬ CopTurnRadiusCaptures G k c r`. -/
theorem not_copTurnRadiusCaptures_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : V → V → Prop)
    (hdist : ∀ c r : V, I c r → ¬ G.edist c r ≤ k)
    (hstep : ∀ c r c' : V, I c r → G.IsStepOrStay c c' →
      ¬ G.edist c' r ≤ k ∧ ∃ r' : V, G.IsStepOrStay r r' ∧ I c' r')
    {c r : V} (hcr : I c r) : ¬ CopTurnRadiusCaptures G k c r := by
  intro hcap
  induction hcap with
  | caught hd => exact hdist _ _ hcr hd
  | copWin hc' hd => exact (hstep _ _ _ hcr hc').1 hd
  | step hc' _ ih =>
    obtain ⟨_, r', hr', hcr'⟩ := hstep _ _ _ hcr hc'
    exact ih r' hr' hcr'

/-- Global robber evasion principle: if for every initial cop vertex `c₁` there exists `r₁` with
`I c₁ r₁` for a valid evasion invariant `I`, then `¬ IsRadiusCaptureWin G k`. -/
theorem not_isRadiusCaptureWin_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : V → V → Prop)
    (hinit : ∀ c₁ : V, ∃ r₁ : V, I c₁ r₁)
    (hdist : ∀ c r : V, I c r → ¬ G.edist c r ≤ k)
    (hstep : ∀ c r c' : V, I c r → G.IsStepOrStay c c' →
      ¬ G.edist c' r ≤ k ∧ ∃ r' : V, G.IsStepOrStay r r' ∧ I c' r') :
    ¬ IsRadiusCaptureWin G k := by
  rintro ⟨c₁, hc₁⟩
  obtain ⟨r₁, hr₁⟩ := hinit c₁
  exact not_copTurnRadiusCaptures_of_invariant I hdist hstep hr₁ (hc₁ r₁)

/-- On an empty vertex type, `IsRadiusCaptureWin G k` is false for every `k`. -/
theorem not_isRadiusCaptureWin_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    ¬ IsRadiusCaptureWin G k := by
  rintro ⟨c₁, _⟩
  exact IsEmpty.false c₁

/-- On an empty vertex type, `radiusCaptureNumber G = ⊤`. -/
theorem radiusCaptureNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    radiusCaptureNumber G = ⊤ :=
  (radiusCaptureNumber_eq_top_iff G).mpr (not_isRadiusCaptureWin_of_isEmpty G)

/-- If `G` is not connected, then `IsRadiusCaptureWin G k` is false for every `k : ℕ` (Section 1).
-/
theorem not_isRadiusCaptureWin_of_not_connected {G : SimpleGraph V} (hconn : ¬ G.Connected)
    (k : ℕ) : ¬ IsRadiusCaptureWin G k := by
  by_cases hempty : IsEmpty V
  · exact not_isRadiusCaptureWin_of_isEmpty G k
  · rw [not_isEmpty_iff] at hempty
    rw [connected_iff_exists_forall_reachable] at hconn
    push Not at hconn
    refine not_isRadiusCaptureWin_of_invariant (fun c r ↦ ¬ G.Reachable c r)
      (fun c₁ ↦ hconn c₁) ?_ ?_
    · intro c r hnr hd
      rw [edist_eq_top_of_not_reachable hnr] at hd
      simp at hd
    · intro c r c' hnr hc'
      have hcc' : G.Reachable c c' := by
        rcases hc' with rfl | hadj
        · exact Reachable.refl c
        · exact hadj.reachable
      have hnr' : ¬ G.Reachable c' r := fun h ↦ hnr (hcc'.trans h)
      refine ⟨fun hd ↦ ?_, r, G.isStepOrStay_refl r, hnr'⟩
      rw [edist_eq_top_of_not_reachable hnr'] at hd
      simp at hd

/-- If `G` is not connected, then `radiusCaptureNumber G = ⊤`. -/
theorem radiusCaptureNumber_eq_top_of_not_connected {G : SimpleGraph V} (hconn : ¬ G.Connected) :
    radiusCaptureNumber G = ⊤ :=
  (radiusCaptureNumber_eq_top_iff G).mpr (not_isRadiusCaptureWin_of_not_connected hconn)

/-- Every inhabited subsingleton graph (`K₁`) has `radiusCaptureNumber G = 0`. -/
theorem radiusCaptureNumber_of_subsingleton [Nonempty V] [Subsingleton V] (G : SimpleGraph V) :
    radiusCaptureNumber G = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, radiusCaptureNumber_le_iff]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨v₀, fun r₁ ↦ .caught ?_⟩
  rw [Subsingleton.elim v₀ r₁, edist_self]
  exact bot_le

/-- Every inhabited complete graph `⊤ : SimpleGraph V` has
`radiusCaptureNumber (⊤ : SimpleGraph V) = 0`. -/
theorem radiusCaptureNumber_top [Nonempty V] :
    radiusCaptureNumber (⊤ : SimpleGraph V) = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, radiusCaptureNumber_le_iff]
  obtain ⟨c₁⟩ := ‹Nonempty V›
  refine ⟨c₁, fun r₁ ↦ ?_⟩
  by_cases hcr : c₁ = r₁
  · subst hcr
    exact .caught (by simp)
  · refine .copWin (Or.inr hcr) (by simp)

/-- If `G` is a cop-win graph (`G.IsCopWin 1` from
`PaperLib.Combinatorics.SimpleGraph.CopNumber`), then `IsRadiusCaptureWin G 0` holds
(Section 1). -/
theorem isRadiusCaptureWin_zero_of_isCopWin {G : SimpleGraph V} (hcop : G.IsCopWin 1) :
    IsRadiusCaptureWin G 0 := by
  obtain ⟨c₀, hc₀⟩ := hcop
  have hbridge : ∀ (c : Fin 1 → V) (r : V), G.RobberFirstCaptures c r →
      ∀ r' : V, G.IsStepOrStay r r' → CopTurnRadiusCaptures G 0 (c 0) r' := by
    intro c r hcap
    induction hcap with
    | @caught c r hr =>
      obtain ⟨i, rfl⟩ := hr
      rw [Fin.eq_zero i]
      intro r' hr'
      exact .copWin hr' (by simp)
    | @step c r resp hlegal _ ih =>
      intro r' hr'
      refine .step (hlegal r' hr' 0) fun r'' hr'' ↦ ih r' hr' r'' hr''
  refine ⟨c₀ 0, fun r₁ ↦ .step (G.isStepOrStay_refl (c₀ 0)) fun r' hr' ↦ ?_⟩
  exact hbridge c₀ r₁ (hc₀ r₁) r' hr'

/-- If `G` is a cop-win graph (`G.IsCopWin 1`), then `radiusCaptureNumber G = 0` (Section 1). -/
theorem radiusCaptureNumber_eq_zero_of_isCopWin {G : SimpleGraph V} (hcop : G.IsCopWin 1) :
    radiusCaptureNumber G = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, radiusCaptureNumber_le_iff]
  exact isRadiusCaptureWin_zero_of_isCopWin hcop

end EvasionAndBaseCases

/-! ### 3. Section 2 Preliminaries: Graph Retracts and Monotonicity of `rc` -/

section Retracts

variable {V W : Type*}

/-- `IsRetractOf H G` states that `H` is a retract of `G`: there exist a graph embedding
`ι : H ↪g G` realizing `H` as an induced subgraph of `G` and a graph homomorphism `f : G →g H`
(the retraction) satisfying `f (ι h) = h` for every `h : W`. -/
@[expose]
def IsRetractOf (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (ι : H ↪g G) (f : G →g H), ∀ h : W, f (ι h) = h

/-- Definitional expansion of `IsRetractOf`. -/
theorem isRetractOf_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsRetractOf H G = ∃ (ι : H ↪g G) (f : G →g H), ∀ h : W, f (ι h) = h := rfl

/-- Logical characterization of `IsRetractOf`. -/
@[simp, grind =]
theorem isRetractOf_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsRetractOf H G ↔ ∃ (ι : H ↪g G) (f : G →g H), ∀ h : W, f (ι h) = h := Iff.rfl

/-- Any graph homomorphism contracts extended graph distances: `H.edist (f x) (f y) ≤ G.edist x y`.
-/
theorem Hom.edist_le {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases hreach : G.Reachable x y
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    rw [← hp]
    exact (SimpleGraph.edist_le (p.map f)).trans_eq (by simp)
  · rw [edist_eq_top_of_not_reachable hreach]
    exact le_top

/-- Any graph homomorphism contracts finite graph distances on connected graphs:
`H.dist (f x) (f y) ≤ G.dist x y`. -/
theorem Hom.dist_le {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (f : G →g H)
    (x y : V) : H.dist (f x) (f y) ≤ G.dist x y := by
  have hreachH : H.Reachable (f x) (f y) := (hG x y).map f
  have hle := Papers.arxiv_2502_10136.Hom.edist_le f x y
  rw [← (hG x y).coe_dist_eq_edist, ← hreachH.coe_dist_eq_edist, Nat.cast_le] at hle
  exact hle

/-- **Remark, distance contraction**: if `H` is an induced subgraph of `G`
via `ι : H ↪g G` and `f : G →g H` is a retraction (`∀ h, f (ι h) = h`), then
`H.edist (f x) (f y) ≤ G.edist x y` for all `x, y : V`. -/
theorem IsRetractOf.edist_retract_le {H : SimpleGraph W} {G : SimpleGraph V}
    (f : G →g H) (x y : V) : H.edist (f x) (f y) ≤ G.edist x y :=
  Papers.arxiv_2502_10136.Hom.edist_le f x y

/-- **Remark, finite-distance contraction**: on a connected graph `G`,
a retraction `f : G →g H` satisfies `H.dist (f x) (f y) ≤ G.dist x y` for all `x, y : V`. -/
theorem IsRetractOf.dist_retract_le {H : SimpleGraph W} {G : SimpleGraph V} (hG : G.Connected)
    (f : G →g H) (x y : V) : H.dist (f x) (f y) ≤ G.dist x y :=
  Papers.arxiv_2502_10136.Hom.dist_le hG f x y

/-- **Remark, isometric subgraph property**: every retract `H` of `G`
(via embedding `ι : H ↪g G`) is an isometric subgraph of `G`: `G.edist (ι x) (ι y) = H.edist x y`.
-/
theorem IsRetractOf.edist_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (ι : H ↪g G) (f : G →g H) (hf : ∀ h : W, f (ι h) = h) (x y : W) :
    G.edist (ι x) (ι y) = H.edist x y := by
  refine le_antisymm (Papers.arxiv_2502_10136.Hom.edist_le ι.toHom x y) ?_
  calc
    H.edist x y = H.edist (f (ι x)) (f (ι y)) := by rw [hf x, hf y]
    _ ≤ G.edist (ι x) (ι y) := Papers.arxiv_2502_10136.Hom.edist_le f (ι x) (ι y)

/-- **Remark, finite isometric property**: on a connected graph `G`,
every retract `H` (via `ι : H ↪g G`) satisfies `G.dist (ι x) (ι y) = H.dist x y`. -/
theorem IsRetractOf.dist_eq {H : SimpleGraph W} {G : SimpleGraph V} (hG : G.Connected)
    (ι : H ↪g G) (f : G →g H) (hf : ∀ h : W, f (ι h) = h) (x y : W) :
    G.dist (ι x) (ι y) = H.dist x y := by
  have hreachH : H.Reachable x y := by
    have hr := (hG (ι x) (ι y)).map f
    rwa [hf x, hf y] at hr
  have heq := IsRetractOf.edist_eq ι f hf x y
  rw [← (hG (ι x) (ι y)).coe_dist_eq_edist, ← hreachH.coe_dist_eq_edist, Nat.cast_inj] at heq
  exact heq

/-- Any graph homomorphism preserves step-or-stay moves. -/
theorem Hom.isStepOrStay {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {u v : V}
    (h : G.IsStepOrStay u v) : H.IsStepOrStay (f u) (f v) :=
  h.imp (congrArg f) fun hadj ↦ f.map_rel hadj

/-- **Theorem**: if `H` is a retract of `G` and `G ∈ \mathcal{CWRC}(k)`,
then `H ∈ \mathcal{CWRC}(k)`. -/
theorem IsRetractOf.isRadiusCaptureWin {H : SimpleGraph W} {G : SimpleGraph V}
    (hret : IsRetractOf H G) {k : ℕ} (hwin : IsRadiusCaptureWin G k) :
    IsRadiusCaptureWin H k := by
  obtain ⟨ι, f, hf⟩ := hret
  obtain ⟨c₁, hc₁⟩ := hwin
  refine ⟨f c₁, fun r₁' ↦ ?_⟩
  suffices ∀ c₁ r₁ : V, CopTurnRadiusCaptures G k c₁ r₁ →
      ∀ r₁' : W, ι r₁' = r₁ → CopTurnRadiusCaptures H k (f c₁) r₁' from
    this c₁ (ι r₁') (hc₁ (ι r₁')) r₁' rfl
  intro c₁ r₁ hGcap
  induction hGcap with
  | @caught c r hd =>
    intro r₁' hr
    subst hr
    refine .caught ?_
    calc
      H.edist (f c) r₁' = H.edist (f c) (f (ι r₁')) := by rw [hf r₁']
      _ ≤ G.edist c (ι r₁') := Papers.arxiv_2502_10136.Hom.edist_le f c (ι r₁')
      _ ≤ k := hd
  | @copWin c r c' hc' hd =>
    intro r₁' hr
    subst hr
    refine .copWin (Papers.arxiv_2502_10136.Hom.isStepOrStay f hc') ?_
    calc
      H.edist (f c') r₁' = H.edist (f c') (f (ι r₁')) := by rw [hf r₁']
      _ ≤ G.edist c' (ι r₁') := Papers.arxiv_2502_10136.Hom.edist_le f c' (ι r₁')
      _ ≤ k := hd
  | @step c r c' hc' _ ih =>
    intro r₁' hr
    subst hr
    refine .step (Papers.arxiv_2502_10136.Hom.isStepOrStay f hc') fun r₂' hr₂' ↦ ?_
    exact ih (ι r₂') (Papers.arxiv_2502_10136.Hom.isStepOrStay ι.toHom hr₂') r₂' rfl

/-- **Theorem, radius capture number form**: for any retract `H` of `G`,
`radiusCaptureNumber H ≤ radiusCaptureNumber G`. -/
theorem IsRetractOf.radiusCaptureNumber_le {H : SimpleGraph W} {G : SimpleGraph V}
    (hret : IsRetractOf H G) : radiusCaptureNumber H ≤ radiusCaptureNumber G := by
  refine le_sInf ?_
  rintro n ⟨k, hwin, rfl⟩
  exact radiusCaptureNumber_le_of_isRadiusCaptureWin (hret.isRadiusCaptureWin hwin)

end Retracts

end Papers.arxiv_2502_10136
