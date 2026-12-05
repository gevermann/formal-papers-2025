module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10941.Defs
public import Papers.arxiv_2509_10941.FlailLemmas
public import Papers.arxiv_2509_10941.GyarfasStep1

/-!
# Cop-Number Bound for `(P_k, E)`-Free Graphs (Section 5 of `arXiv:2509.10941`)

This module formalizes Section 5 of Alexander Clow and Erin Meger, *Cops and Robbers on Graphs
with Path Constraints* (`arXiv:2509.10941`):

- `eMoveToward` and `step1Idx`: index trajectories walking along the Step 1 induced path toward
  the robber's neighbor `w q`.
- `eFree_step2_arrival_bound`: explicit assignment of the lead cop, shadow cop, and `m` trailing
  cops from the Step 1 stride-2 configuration, bounding the arrival distance of the `r`-th
  trailing cop by `max 3 (2 * r + 1)`.
- `step2EConfig`, `step2EConfig_legal`, and `step2_eFree_coverage`: the Step 2 single-file cop
  schedule (with the early-move-to-`u 2` caveat on even turns) covering
  `{u 1, u 2, u (i - 1), u i} ∪ {u x | x ≡ i (mod 2)}` for all `1 ≤ i ≤ k - 2`.
- `eFree_step2_capture`: the Step 2 winning strategy combining coverage with Lemma 5.1
  (`inducedPath_flail_e_free`) to either capture the robber or build a forbidden induced `P_k`.
- `theorem_1_5_e_free` (Theorem 1.5) and `corollary_path_claw_free`: every connected
  `(P_k, E)`-free graph (and in particular every connected `(P_k, claw)`-free graph) has cop
  number at most `⌈(k - 1) / 2⌉ + 3`.

All results are proved under standard Lean axioms.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### 1. Path-Index Walk and Step 1 Position Indices -/

section IndexTrajectories

/-- Index after walking `i` steps along a path from `s` toward `q`, stopping once `q` is reached.
-/
def eMoveToward (q s i : ℕ) : ℕ :=
  if s ≤ q then min q (s + i) else max q (s - i)

/-- Definitional expansion of `eMoveToward`. -/
theorem eMoveToward_def (q s i : ℕ) :
    eMoveToward q s i = if s ≤ q then min q (s + i) else max q (s - i) := by
  rfl

@[simp]
theorem eMoveToward_zero (q s : ℕ) : eMoveToward q s 0 = s := by
  rw [eMoveToward_def]
  split_ifs <;> omega

/-- Once `i` reaches the distance between `s` and `q`, `eMoveToward q s i` equals `q`. -/
theorem eMoveToward_eq_of_le {q s i : ℕ} (h : Int.natAbs ((s : ℤ) - (q : ℤ)) ≤ i) :
    eMoveToward q s i = q := by
  rw [eMoveToward_def]
  split_ifs <;> omega

/-- Walking from `s ≤ t` toward `q ≤ t` stays within `[0, t]`. -/
theorem eMoveToward_le {t q s i : ℕ} (hq : q ≤ t) (hs : s ≤ t) :
    eMoveToward q s i ≤ t := by
  rw [eMoveToward_def]
  split_ifs <;> omega

/-- One step of `eMoveToward` changes the index by at most `1`. -/
theorem eMoveToward_step_cases (q s i : ℕ) :
    eMoveToward q s (i + 1) = eMoveToward q s i ∨
    eMoveToward q s (i + 1) = eMoveToward q s i + 1 ∨
    eMoveToward q s i = eMoveToward q s (i + 1) + 1 := by
  rw [eMoveToward_def, eMoveToward_def]
  split_ifs <;> omega

/-- Along an adjacent vertex sequence `w 0, ..., w t`, advancing `eMoveToward` by one turn is a
legal step-or-stay in `G`. -/
theorem eMoveToward_isStepOrStay {V : Type*} {G : SimpleGraph V} {w : ℕ → V} {t q s i : ℕ}
    (hw : ∀ j < t, G.Adj (w j) (w (j + 1))) (hq : q ≤ t) (hs : s ≤ t) :
    G.IsStepOrStay (w (eMoveToward q s i)) (w (eMoveToward q s (i + 1))) := by
  have h1 : eMoveToward q s i ≤ t := eMoveToward_le hq hs
  have h2 : eMoveToward q s (i + 1) ≤ t := eMoveToward_le hq hs
  rcases eMoveToward_step_cases q s i with heq | hinc | hdec
  · rw [heq]
    exact G.isStepOrStay_refl _
  · rw [hinc]
    exact SimpleGraph.IsStepOrStay.of_adj (hw _ (by omega))
  · rw [hdec]
    exact SimpleGraph.IsStepOrStay.of_adj (hw _ (by omega)).symm

/-- Starting path index of each cop in the stride-2 Step 1 configuration at round `t`. -/
def step1Idx {m : ℕ} (t : ℕ) : StrategyCop m → ℕ
  | .up => t
  | .down => 0
  | .ddown => 0
  | .path j => t - 2 * j.1

/-- Definitional expansion of `step1Idx`. -/
theorem step1Idx_def {m : ℕ} (t : ℕ) :
    step1Idx (m := m) t = fun
      | .up => t
      | .down => 0
      | .ddown => 0
      | .path j => t - 2 * j.1 := by
  funext c
  cases c <;> rfl

@[simp]
theorem step1Idx_up {m : ℕ} (t : ℕ) : step1Idx (m := m) t .up = t := by
  rw [step1Idx_def]

@[simp]
theorem step1Idx_down {m : ℕ} (t : ℕ) : step1Idx (m := m) t .down = 0 := by
  rw [step1Idx_def]

@[simp]
theorem step1Idx_ddown {m : ℕ} (t : ℕ) : step1Idx (m := m) t .ddown = 0 := by
  rw [step1Idx_def]

@[simp]
theorem step1Idx_path {m : ℕ} (t : ℕ) (j : Fin m) :
    step1Idx (m := m) t (.path j) = t - 2 * j.1 := by
  rw [step1Idx_def]

/-- Every cop's Step 1 starting index is at most `t`. -/
theorem step1Idx_le {m : ℕ} (t : ℕ) (c : StrategyCop m) : step1Idx t c ≤ t := by
  cases c <;> simp

/-- The stride-2 Step 1 configuration evaluates `w` at `step1Idx t c`. -/
theorem step1Config_eq_step1Idx {V : Type*} {m : ℕ} (w : ℕ → V) (t : ℕ) (c : StrategyCop m) :
    step1Config w 2 m t c = w (step1Idx t c) := by
  cases c <;> simp

end IndexTrajectories

/-! ### 2. Arrival Counting Bound for Step 2 Cops -/

section ArrivalBound

/-- **Arrival counting bound** (Section 5 of `arXiv:2509.10941`): when `k ≥ 4`, `m = k / 2`,
`t ≤ k - 2`, `1 ≤ q < t`, and `q ≢ t (mod 2)`, the stride-2 Step 1 configuration places a lead cop
at `w (q + 1)`, a distinct shadow cop at `w (q - 1)`, and `m` additional distinct cops
`extra 0, ..., extra (m - 1)` whose path distances to `w q` satisfy
`|step1Idx t (extra r) - q| ≤ max 3 (2 * r + 1)`. -/
theorem eFree_step2_arrival_bound {k t q : ℕ}
    (hk : 4 ≤ k) (ht : t ≤ k - 2) (hq1 : 1 ≤ q) (hqt : q + 1 ≤ t) (hpar : q % 2 ≠ t % 2) :
    let m := k / 2
    ∃ (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m),
      shadow ≠ lead ∧
      step1Idx t lead = q + 1 ∧
      step1Idx t shadow = q - 1 ∧
      (∀ r : Fin m, extra r ≠ lead ∧ extra r ≠ shadow) ∧
      (∀ r : Fin m, Int.natAbs ((step1Idx t (extra r) : ℤ) - (q : ℤ)) ≤ max 3 (2 * r.1 + 1)) := by
  intro m
  have hm : 2 ≤ m := by omega
  let a : ℕ := (t - (q + 1)) / 2
  have ha_eq : 2 * a + (q + 1) = t := by omega
  have ha_lt : a + 1 < m := by omega
  let b : ℕ := m - 2 - a
  have hab : a + b + 2 = m := by omega
  have hq_ub : q ≤ 2 * b + 2 := by omega
  let lead : StrategyCop m := .path ⟨a, by omega⟩
  let shadow : StrategyCop m := .path ⟨a + 1, ha_lt⟩
  let upSide : Fin (a + 1) → StrategyCop m := fun s ↦
    if h : s.1 < a then .path ⟨a - 1 - s.1, by omega⟩ else .up
  let loSide : Fin (b + 2) → StrategyCop m := fun s ↦
    if h : s.1 < b then .path ⟨a + 2 + s.1, by omega⟩
    else if s.1 = b then .down
    else .ddown
  have hup_inj : Function.Injective upSide := by
    intro s₁ s₂ h
    dsimp only [upSide] at h
    split_ifs at h <;> try cases h
    · injection h with hfin
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  have hlo_inj : Function.Injective loSide := by
    intro s₁ s₂ h
    dsimp only [loSide] at h
    split_ifs at h <;> try cases h
    · injection h with hfin
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  have hdisj_side : ∀ (s₁ : Fin (a + 1)) (s₂ : Fin (b + 2)), upSide s₁ ≠ loSide s₂ := by
    intro s₁ s₂ h
    dsimp only [upSide, loSide] at h
    split_ifs at h
    injection h with hfin
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  have hup_ne : ∀ s : Fin (a + 1), upSide s ≠ lead ∧ upSide s ≠ shadow := by
    intro s
    constructor <;> intro h <;> dsimp only [upSide, lead, shadow] at h <;>
      split_ifs at h <;> try cases h
    · injection h with hfin; have hval := congrArg Fin.val hfin; dsimp at hval; omega
    · injection h with hfin; have hval := congrArg Fin.val hfin; dsimp at hval; omega
  have hlo_ne : ∀ s : Fin (b + 2), loSide s ≠ lead ∧ loSide s ≠ shadow := by
    intro s
    constructor <;> intro h <;> dsimp only [loSide, lead, shadow] at h <;>
      split_ifs at h <;> try cases h
    · injection h with hfin; have hval := congrArg Fin.val hfin; dsimp at hval; omega
    · injection h with hfin; have hval := congrArg Fin.val hfin; dsimp at hval; omega
  have hup_dist : ∀ s : Fin (a + 1),
      Int.natAbs ((step1Idx t (upSide s) : ℤ) - (q : ℤ)) ≤ 2 * s.1 + 3 := by
    intro s
    dsimp only [upSide]
    split_ifs <;> simp <;> omega
  have hlo_dist : ∀ s : Fin (b + 2),
      Int.natAbs ((step1Idx t (loSide s) : ℤ) - (q : ℤ)) ≤ 2 * s.1 + 3 := by
    intro s
    dsimp only [loSide]
    split_ifs <;> simp <;> omega
  let M : ℕ := min (a + 1) (b + 2)
  let sideOf : Fin m → Fin (a + 1) ⊕ Fin (b + 2) := fun r ↦
    if h1 : r.1 < 2 * M then
      if r.1 % 2 = 0 then .inl ⟨r.1 / 2, by omega⟩
      else .inr ⟨r.1 / 2, by omega⟩
    else if h2 : a + 1 ≤ b + 2 then
      .inr ⟨r.1 - (a + 1), by omega⟩
    else
      .inl ⟨r.1 - (b + 2), by omega⟩
  have hside_inj : Function.Injective sideOf := by
    intro r₁ r₂ h
    dsimp only [sideOf] at h
    split_ifs at h <;> try cases h
    all_goals
      injection h with hfin
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
  let extraFn : Fin m → StrategyCop m := fun r ↦
    Sum.elim upSide loSide (sideOf r)
  have hextra_inj : Function.Injective extraFn := by
    intro r₁ r₂ h
    apply hside_inj
    dsimp only [extraFn] at h
    cases h1 : sideOf r₁ <;> cases h2 : sideOf r₂ <;> rw [h1, h2] at h <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (hup_inj h)
    · exact (hdisj_side _ _ h).elim
    · exact (hdisj_side _ _ h.symm).elim
    · exact congrArg Sum.inr (hlo_inj h)
  refine ⟨lead, shadow, ⟨extraFn, hextra_inj⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    dsimp only [lead, shadow] at h
    injection h with hfin
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  · simp only [lead, step1Idx_path]
    omega
  · simp only [shadow, step1Idx_path]
    omega
  · intro r
    dsimp only [Function.Embedding.coeFn_mk, extraFn]
    cases sideOf r with
    | inl s => exact hup_ne s
    | inr s => exact hlo_ne s
  · intro r
    dsimp only [Function.Embedding.coeFn_mk, extraFn, sideOf]
    split_ifs with h1 h2 h3 <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · have h := hup_dist ⟨r.1 / 2, by omega⟩
      dsimp at h
      omega
    · have h := hlo_dist ⟨r.1 / 2, by omega⟩
      dsimp at h
      omega
    · have h := hlo_dist ⟨r.1 - (a + 1), by omega⟩
      dsimp at h
      omega
    · have h := hup_dist ⟨r.1 - (b + 2), by omega⟩
      dsimp at h
      omega

end ArrivalBound

/-! ### 3. Step 2 Cop Schedule, Legality, and Coverage -/

section Step2Schedule

/-- Step 2 cop configuration at turn `i` along the Step 1 path `w` and the 1-indexed Step 2
Gyárfás path `u 1, u 2, ...` (`u 1 = w q`):
- `lead` (`𝒞^0`) moves from `w (q + 1)` to `u 1`, then follows `u i`;
- `shadow` (`𝒞^*`) moves from `w (q - 1)` to `u 1`, stays at `u 1` on turn 2, then follows
  `u (i - 1)`;
- `extra 0` (`D_1`) walks along `w` to `w q = u 1` by turn 3, then follows `u (i - 2)`;
- `extra r` (`r ≥ 1`, representing `D_{r+1}`) walks along `w` to `w q = u 1` by turn `2r + 1`,
  stays until turn `2r + 2`, moves early to `u 2` on turn `2r + 3`, waits one turn on `u 2`, and
  then follows `u (i - 2(r + 1))`;
- the remaining spare cop stays at its starting vertex on `w`. -/
def step2EConfig {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m)
    (i : ℕ) (c : StrategyCop m) : V :=
  if c = lead then
    if i = 0 then w (step1Idx t c) else u i
  else if c = shadow then
    if i = 0 then w (step1Idx t c)
    else if i = 1 then u 1
    else u (i - 1)
  else
    match (List.finRange m).find? (fun r ↦ decide (extra r = c)) with
    | some r =>
      if r.1 = 0 then
        if i ≤ 3 then w (eMoveToward q (step1Idx t c) i)
        else u (i - 2)
      else
        let r₁ := r.1 + 1
        if i ≤ 2 * r₁ then w (eMoveToward q (step1Idx t c) i)
        else if i = 2 * r₁ + 1 then u 2
        else u (i - 2 * r₁)
    | none => w (step1Idx t c)

/-- Definitional expansion of `step2EConfig`. -/
theorem step2EConfig_def {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m) (i : ℕ) :
    step2EConfig t q w u lead shadow extra i = fun c ↦
      if c = lead then
        if i = 0 then w (step1Idx t c) else u i
      else if c = shadow then
        if i = 0 then w (step1Idx t c)
        else if i = 1 then u 1
        else u (i - 1)
      else
        match (List.finRange m).find? (fun r ↦ decide (extra r = c)) with
        | some r =>
          if r.1 = 0 then
            if i ≤ 3 then w (eMoveToward q (step1Idx t c) i)
            else u (i - 2)
          else
            let r₁ := r.1 + 1
            if i ≤ 2 * r₁ then w (eMoveToward q (step1Idx t c) i)
            else if i = 2 * r₁ + 1 then u 2
            else u (i - 2 * r₁)
        | none => w (step1Idx t c) := by
  rfl

private theorem finRange_find?_extra {m : ℕ} (extra : Fin m ↪ StrategyCop m) (r : Fin m) :
    (List.finRange m).find? (fun r' ↦ decide (extra r' = extra r)) = some r := by
  cases h : (List.finRange m).find? (fun r' ↦ decide (extra r' = extra r)) with
  | none =>
    have hnone := List.find?_eq_none.mp h r (List.mem_finRange r)
    simp at hnone
  | some r' =>
    have hmem : extra r' = extra r := by simpa using List.find?_some h
    exact congrArg some (extra.injective hmem)

/-- At round `0`, `step2EConfig` agrees with the stride-2 Step 1 configuration
`step1Config w 2 m t`. -/
@[simp]
theorem step2EConfig_zero {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m) (c : StrategyCop m) :
    step2EConfig t q w u lead shadow extra 0 c = step1Config w 2 m t c := by
  rw [step2EConfig_def, step1Config_eq_step1Idx]
  dsimp only
  by_cases hcl : c = lead
  · simp [hcl]
  · by_cases hcs : c = shadow
    · simp [hcs]
    · simp only [hcl, hcs, ↓reduceIte]
      cases (List.finRange m).find? (fun r ↦ decide (extra r = c)) with
      | none => rfl
      | some r =>
        dsimp only
        split_ifs <;> first | omega | simp

/-- Position of the lead cop for `i ≥ 1`. -/
theorem step2EConfig_lead {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m) {i : ℕ} (hi : 1 ≤ i) :
    step2EConfig t q w u lead shadow extra i lead = u i := by
  rw [step2EConfig_def]
  simp [Nat.ne_of_gt hi]

/-- Position of the shadow cop for `i ≥ 2`. -/
theorem step2EConfig_shadow {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m)
    (hsl : shadow ≠ lead) {i : ℕ} (hi : 2 ≤ i) :
    step2EConfig t q w u lead shadow extra i shadow = u (i - 1) := by
  rw [step2EConfig_def]
  dsimp only
  simp [hsl, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- Position of the first trailing cop `extra ⟨0, hm⟩` at turn `i`. -/
theorem step2EConfig_extra_zero {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m)
    (hm : 0 < m) (hne : extra ⟨0, hm⟩ ≠ lead ∧ extra ⟨0, hm⟩ ≠ shadow) (i : ℕ) :
    step2EConfig t q w u lead shadow extra i (extra ⟨0, hm⟩) =
      if i ≤ 3 then w (eMoveToward q (step1Idx t (extra ⟨0, hm⟩)) i) else u (i - 2) := by
  rw [step2EConfig_def]
  dsimp only
  simp only [hne.1, hne.2, ↓reduceIte, finRange_find?_extra]

/-- Position of trailing cop `extra r` (`r.1 ≥ 1`) at turn `i`. -/
theorem step2EConfig_extra_pos {V : Type*} {m : ℕ} (t q : ℕ) (w u : ℕ → V)
    (lead shadow : StrategyCop m) (extra : Fin m ↪ StrategyCop m)
    {r : Fin m} (hr : 1 ≤ r.1) (hne : extra r ≠ lead ∧ extra r ≠ shadow) (i : ℕ) :
    step2EConfig t q w u lead shadow extra i (extra r) =
      let r₁ := r.1 + 1
      if i ≤ 2 * r₁ then w (eMoveToward q (step1Idx t (extra r)) i)
      else if i = 2 * r₁ + 1 then u 2
      else u (i - 2 * r₁) := by
  rw [step2EConfig_def]
  dsimp only
  simp only [hne.1, hne.2, ↓reduceIte, finRange_find?_extra, Nat.ne_of_gt hr]

/-- `step2EConfig` at round `i` depends only on the values `u 1, ..., u i`. -/
theorem step2EConfig_congr {V : Type*} {m : ℕ} {t q i : ℕ} {w u₁ u₂ : ℕ → V}
    {lead shadow : StrategyCop m} {extra : Fin m ↪ StrategyCop m}
    (hu : ∀ x, 1 ≤ x → x ≤ i → u₁ x = u₂ x) :
    step2EConfig t q w u₁ lead shadow extra i = step2EConfig t q w u₂ lead shadow extra i := by
  funext c
  rw [step2EConfig_def, step2EConfig_def]
  dsimp only
  by_cases hcl : c = lead
  · simp only [hcl, ↓reduceIte]
    split_ifs
    · rfl
    · exact hu i (by omega) (le_refl i)
  · simp only [hcl, ↓reduceIte]
    by_cases hcs : c = shadow
    · simp only [hcs, ↓reduceIte]
      split_ifs
      · rfl
      · exact hu 1 (le_refl 1) (by omega)
      · exact hu (i - 1) (by omega) (by omega)
    · simp only [hcs, ↓reduceIte]
      cases (List.finRange m).find? (fun r ↦ decide (extra r = c)) with
      | none => rfl
      | some r =>
        dsimp only
        split_ifs
        · rfl
        · exact hu (i - 2) (by omega) (by omega)
        · rfl
        · exact hu 2 (by omega) (by omega)
        · exact hu (i - 2 * (r.1 + 1)) (by omega) (by omega)

/-- Advancing `step2EConfig` from round `i` to round `i + 1` is a legal cop step. -/
theorem step2EConfig_legal {V : Type*} {G : SimpleGraph V} {m : ℕ} {t q i : ℕ}
    {w u : ℕ → V} {lead shadow : StrategyCop m} {extra : Fin m ↪ StrategyCop m}
    (hw : ∀ j < t, G.Adj (w j) (w (j + 1))) (hq1 : 1 ≤ q) (hqt : q + 1 ≤ t)
    (hu1 : u 1 = w q) (hu : ∀ a, 1 ≤ a → a ≤ i → G.IsStepOrStay (u a) (u (a + 1)))
    (hlead : step1Idx t lead = q + 1) (hshadow : step1Idx t shadow = q - 1)
    (hdist : ∀ r : Fin m,
      Int.natAbs ((step1Idx t (extra r) : ℤ) - (q : ℤ)) ≤ max 3 (2 * r.1 + 1)) :
    G.IsLegalCopStep
      (step2EConfig t q w u lead shadow extra i)
      (step2EConfig t q w u lead shadow extra (i + 1)) := by
  rw [SimpleGraph.isLegalCopStep_iff]
  intro c
  rw [step2EConfig_def, step2EConfig_def]
  dsimp only
  by_cases hcl : c = lead
  · subst hcl
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, hlead, hu1]
      exact SimpleGraph.IsStepOrStay.of_adj (hw q (by omega)).symm
    · simp only [hi0, ↓reduceIte]
      exact hu i (by omega) (le_refl i)
  · simp only [hcl, ↓reduceIte]
    by_cases hcs : c = shadow
    · subst hcs
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, hshadow, hu1]
        have hqsub : q - 1 + 1 = q := by omega
        have hadj := hw (q - 1) (by omega)
        rw [hqsub] at hadj
        exact SimpleGraph.IsStepOrStay.of_adj hadj
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i = 1
        · subst hi1
          simp only [↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_one]
          exact G.isStepOrStay_refl _
        · have hi1' : i + 1 ≠ 1 := by omega
          simp only [hi1, hi1', ↓reduceIte]
          have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
          rw [hsub]
          exact hu (i - 1) (by omega) (by omega)
    · simp only [hcs, ↓reduceIte]
      cases hfind : (List.finRange m).find? (fun r ↦ decide (extra r = c)) with
      | none => exact G.isStepOrStay_refl _
      | some r =>
        dsimp only
        have hrc : extra r = c := by simpa using List.find?_some hfind
        have hdr : Int.natAbs ((step1Idx t c : ℤ) - (q : ℤ)) ≤ max 3 (2 * r.1 + 1) := by
          rw [← hrc]; exact hdist r
        by_cases hr0 : r.1 = 0
        · simp only [hr0, ↓reduceIte]
          by_cases hi3 : i ≤ 3
          · simp only [hi3, ↓reduceIte]
            by_cases hi3' : i + 1 ≤ 3
            · simp only [hi3', ↓reduceIte]
              exact eMoveToward_isStepOrStay hw (by omega) (step1Idx_le t c)
            · simp only [hi3', ↓reduceIte]
              have hi_eq : i = 3 := by omega
              subst hi_eq
              have hmt : eMoveToward q (step1Idx t c) 3 = q :=
                eMoveToward_eq_of_le (by omega)
              rw [hmt, ← hu1]
              exact hu 1 (le_refl 1) (by omega)
          · have hi3' : ¬ i + 1 ≤ 3 := by omega
            simp only [hi3, hi3', ↓reduceIte]
            have hsub : i + 1 - 2 = (i - 2) + 1 := by omega
            rw [hsub]
            exact hu (i - 2) (by omega) (by omega)
        · simp only [hr0, ↓reduceIte]
          set r₁ := r.1 + 1 with hr₁_def
          by_cases hi2r : i ≤ 2 * r₁
          · simp only [hi2r, ↓reduceIte]
            by_cases hi2r' : i + 1 ≤ 2 * r₁
            · simp only [hi2r', ↓reduceIte]
              exact eMoveToward_isStepOrStay hw (by omega) (step1Idx_le t c)
            · have hi_eq : i = 2 * r₁ := by omega
              rw [hi_eq]
              have hnot : ¬ 2 * r₁ + 1 ≤ 2 * r₁ := by omega
              simp only [hnot, ↓reduceIte]
              have hmt : eMoveToward q (step1Idx t c) (2 * r₁) = q :=
                eMoveToward_eq_of_le (by omega)
              rw [hmt, ← hu1]
              exact hu 1 (le_refl 1) (by omega)
          · have hi2r' : ¬ i + 1 ≤ 2 * r₁ := by omega
            simp only [hi2r, hi2r', ↓reduceIte]
            by_cases hi2r1 : i = 2 * r₁ + 1
            · rw [hi2r1]
              have hne' : 2 * r₁ + 1 + 1 ≠ 2 * r₁ + 1 := by omega
              simp only [hne', ↓reduceIte]
              have hsub : 2 * r₁ + 1 + 1 - 2 * r₁ = 2 := by omega
              rw [hsub]
              exact G.isStepOrStay_refl _
            · have hne' : i + 1 ≠ 2 * r₁ + 1 := by omega
              simp only [hi2r1, hne', ↓reduceIte]
              have hsub : i + 1 - 2 * r₁ = (i - 2 * r₁) + 1 := by omega
              rw [hsub]
              exact hu (i - 2 * r₁) (by omega) (by omega)

/-- **Step 2 coverage lemma** (Section 5 of `arXiv:2509.10941`): for every `1 ≤ i ≤ k - 2` and
every `1 ≤ x ≤ i` lying in `{1, 2, i - 1, i} ∪ {x | x ≡ i (mod 2)}`, some cop in `step2EConfig`
occupies `u x` at round `i`. -/
theorem step2_eFree_coverage {V : Type*} {k t q i x : ℕ}
    {w u : ℕ → V} {lead shadow : StrategyCop (k / 2)} {extra : Fin (k / 2) ↪ StrategyCop (k / 2)}
    (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2) (hx1 : 1 ≤ x) (hxi : x ≤ i)
    (hu1 : u 1 = w q) (hsl : shadow ≠ lead)
    (hne : ∀ r : Fin (k / 2), extra r ≠ lead ∧ extra r ≠ shadow)
    (hdist : ∀ r : Fin (k / 2),
      Int.natAbs ((step1Idx t (extra r) : ℤ) - (q : ℤ)) ≤ max 3 (2 * r.1 + 1))
    (hcov : x = 1 ∨ x = 2 ∨ x = i ∨ x = i - 1 ∨ x % 2 = i % 2) :
    ∃ c : StrategyCop (k / 2), step2EConfig t q w u lead shadow extra i c = u x := by
  have hm : 2 ≤ k / 2 := by omega
  have hcov_one : ∀ j, 1 ≤ j → j ≤ k - 2 →
      ∃ c : StrategyCop (k / 2), step2EConfig t q w u lead shadow extra j c = u 1 := by
    intro j hj1 hjk
    by_cases hj1' : j = 1
    · subst hj1'
      exact ⟨lead, step2EConfig_lead t q w u lead shadow extra (le_refl 1)⟩
    · by_cases hj2' : j = 2
      · subst hj2'
        exact ⟨shadow, step2EConfig_shadow t q w u lead shadow extra hsl (le_refl 2)⟩
      · by_cases hj3' : j = 3
        · subst hj3'
          let r0 : Fin (k / 2) := ⟨0, by omega⟩
          refine ⟨extra r0, ?_⟩
          rw [step2EConfig_extra_zero t q w u lead shadow extra (by omega) (hne r0) 3, hu1]
          have hd0 := hdist r0
          dsimp [r0] at hd0
          simp only [le_refl, ↓reduceIte]
          rw [eMoveToward_eq_of_le (by omega)]
        · let r₁ : ℕ := (j + 1) / 2
          let r : Fin (k / 2) := ⟨r₁ - 1, by omega⟩
          refine ⟨extra r, ?_⟩
          rw [step2EConfig_extra_pos t q w u lead shadow extra (by dsimp [r]; omega) (hne r) j]
          dsimp only [r]
          have hle : j ≤ 2 * (r₁ - 1 + 1) := by omega
          have hdr := hdist r
          dsimp [r] at hdr
          simp only [hle, ↓reduceIte, hu1]
          rw [eMoveToward_eq_of_le (by omega)]
  rcases hcov with rfl | rfl | rfl | rfl | hpar
  · exact hcov_one i hi1 hik
  · by_cases hi2' : i = 2
    · subst hi2'
      exact ⟨lead, step2EConfig_lead t q w u lead shadow extra (by omega)⟩
    · by_cases hi3' : i = 3
      · subst hi3'
        exact ⟨shadow, step2EConfig_shadow t q w u lead shadow extra hsl (by omega)⟩
      · by_cases hi4' : i = 4
        · subst hi4'
          let r0 : Fin (k / 2) := ⟨0, by omega⟩
          refine ⟨extra r0, ?_⟩
          rw [step2EConfig_extra_zero t q w u lead shadow extra (by omega) (hne r0) 4]
          simp
        · let r₁ : ℕ := (i - 1) / 2
          let r : Fin (k / 2) := ⟨r₁ - 1, by omega⟩
          refine ⟨extra r, ?_⟩
          rw [step2EConfig_extra_pos t q w u lead shadow extra (by dsimp [r]; omega) (hne r) i]
          dsimp only [r]
          have hgt : ¬ i ≤ 2 * (r₁ - 1 + 1) := by omega
          simp only [hgt, ↓reduceIte]
          split_ifs
          · rfl
          · congr 1
            omega
  · exact ⟨lead, step2EConfig_lead t q w u lead shadow extra hi1⟩
  · exact ⟨shadow, step2EConfig_shadow t q w u lead shadow extra hsl (by omega)⟩
  · by_cases hxi' : x = i
    · subst hxi'
      exact ⟨lead, step2EConfig_lead t q w u lead shadow extra hi1⟩
    · by_cases hx1' : x = 1
      · subst hx1'
        exact hcov_one i hi1 hik
      · let r₁ : ℕ := (i - x) / 2
        by_cases hr1 : r₁ = 1
        · let r0 : Fin (k / 2) := ⟨0, by omega⟩
          refine ⟨extra r0, ?_⟩
          rw [step2EConfig_extra_zero t q w u lead shadow extra (by omega) (hne r0) i]
          have hgt : ¬ i ≤ 3 := by omega
          simp only [hgt, ↓reduceIte]
          congr 1
          omega
        · let r : Fin (k / 2) := ⟨r₁ - 1, by omega⟩
          refine ⟨extra r, ?_⟩
          rw [step2EConfig_extra_pos t q w u lead shadow extra (by dsimp [r]; omega) (hne r) i]
          dsimp only [r]
          have hgt1 : ¬ i ≤ 2 * (r₁ - 1 + 1) := by omega
          have hne1 : i ≠ 2 * (r₁ - 1 + 1) + 1 := by omega
          simp only [hgt1, hne1, ↓reduceIte]
          congr 1
          omega

end Step2Schedule

/-! ### 4. Step 2 Capture Strategy and Theorem 1.5 -/

section MainTheorem

private def step2PathSeq {V : Type*} (u : ℕ → V) (rPrev : V) (i : ℕ) : Fin (i + 1) → V :=
  fun a ↦ if a.1 < i then u (a.1 + 1) else rPrev

private theorem step2PathSeq_update_eq_snoc {V : Type*} (u : ℕ → V) (rPrev rCurr : V) (i : ℕ) :
    step2PathSeq (Function.update u (i + 1) rPrev) rCurr (i + 1) =
      Fin.snoc (step2PathSeq u rPrev i) rCurr := by
  funext a
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · simp [step2PathSeq]
  · simp only [Fin.snoc_castSucc, step2PathSeq, Fin.val_castSucc, a'.2, ↓reduceIte]
    by_cases hlt : a'.1 < i
    · simp only [hlt, ↓reduceIte]
      exact Function.update_of_ne (show a'.1 + 1 ≠ i + 1 by omega) rPrev u
    · have heq : a'.1 = i := by omega
      simp [heq]

/-- Core flail-extension step: if no cop in `step2EConfig` at round `i` can capture `rCurr`,
then `rCurr` is neither equal nor adjacent to any of `u 1, ..., u i`, extending the induced path
`u 1, ..., u i, rPrev` to length `i + 2`. -/
private theorem step2_extend_inducedPath {V : Type*} {G : SimpleGraph V} {k t q i : ℕ}
    {w u : ℕ → V} {lead shadow : StrategyCop (k / 2)} {extra : Fin (k / 2) ↪ StrategyCop (k / 2)}
    {rPrev rCurr : V}
    (hE : G.IsInducedSubgraphFree eGraph) (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2)
    (hu1 : u 1 = w q) (hsl : shadow ≠ lead)
    (hne : ∀ r : Fin (k / 2), extra r ≠ lead ∧ extra r ≠ shadow)
    (hdist : ∀ r : Fin (k / 2),
      Int.natAbs ((step1Idx t (extra r) : ℤ) - (q : ℤ)) ≤ max 3 (2 * r.1 + 1))
    (hpath : IsInducedPathSeq G (i + 1) (step2PathSeq u rPrev i))
    (hadj_r : G.Adj rPrev rCurr)
    (hcap : ∀ c : StrategyCop (k / 2),
      ¬ G.IsStepOrStay (step2EConfig t q w u lead shadow extra i c) rCurr) :
    IsInducedPathSeq G (i + 2) (Fin.snoc (step2PathSeq u rPrev i) rCurr) := by
  have hno_cov : ∀ x, 1 ≤ x → x ≤ i →
      (x = 1 ∨ x = 2 ∨ x = i ∨ x = i - 1 ∨ x % 2 = i % 2) →
      rCurr ≠ u x ∧ ¬ G.Adj (u x) rCurr := by
    intro x hx1 hxi hcov
    obtain ⟨c, hc⟩ := step2_eFree_coverage hk hi1 hik hx1 hxi hu1 hsl hne hdist hcov
    have hnc := hcap c
    rw [hc, SimpleGraph.isStepOrStay_iff] at hnc
    push Not at hnc
    exact ⟨hnc.1.symm, hnc.2⟩
  have hne_u : ∀ x, 1 ≤ x → x ≤ i → rCurr ≠ u x := by
    intro x hx1 hxi heq
    have hadj_x : G.Adj (step2PathSeq u rPrev i ⟨x - 1, by omega⟩)
        (step2PathSeq u rPrev i (Fin.last i)) := by
      have hlt : x - 1 < i := by omega
      have hsub : x - 1 + 1 = x := by omega
      simpa [step2PathSeq, hlt, hsub, heq] using hadj_r.symm
    have hiff := (hpath.adj_iff ⟨x - 1, by omega⟩ (Fin.last i)).mp hadj_x
    simp only [Fin.val_last] at hiff
    have hxi_eq : x = i := by omega
    subst hxi_eq
    exact (hno_cov x hx1 hxi (.inr (.inr (.inl rfl)))).1 heq
  have hnadj_u : ∀ x, 1 ≤ x → x ≤ i → ¬ G.Adj (u x) rCurr := by
    intro x hx1 hxi hadjx
    classical
    have hex : ∃ y, 1 ≤ y ∧ y ≤ i ∧ G.Adj (u y) rCurr := ⟨x, hx1, hxi, hadjx⟩
    let ℓ := Nat.find hex
    obtain ⟨hℓ1, hℓi, hℓadj⟩ := Nat.find_spec hex
    have hℓ_ne1 : ℓ ≠ 1 := fun h ↦ (hno_cov ℓ hℓ1 hℓi (.inl h)).2 hℓadj
    have hℓ_ne2 : ℓ ≠ 2 := fun h ↦ (hno_cov ℓ hℓ1 hℓi (.inr (.inl h))).2 hℓadj
    have hℓ_nei : ℓ ≠ i := fun h ↦ (hno_cov ℓ hℓ1 hℓi (.inr (.inr (.inl h)))).2 hℓadj
    have hℓ_nei1 : ℓ ≠ i - 1 := fun h ↦
      (hno_cov ℓ hℓ1 hℓi (.inr (.inr (.inr (.inl h))))).2 hℓadj
    have hℓ_par : ℓ % 2 ≠ i % 2 := fun h ↦
      (hno_cov ℓ hℓ1 hℓi (.inr (.inr (.inr (.inr h))))).2 hℓadj
    have hi6 : 6 ≤ i := by omega
    have hnot_mem : rCurr ∉ Set.range (step2PathSeq u rPrev i) := by
      rintro ⟨a, ha⟩
      dsimp only [step2PathSeq] at ha
      split_ifs at ha with hlt
      · exact hne_u (a.1 + 1) (by omega) (by omega) ha.symm
      · exact hadj_r.ne ha
    have hlast : G.Adj (step2PathSeq u rPrev i (Fin.last i)) rCurr := by
      simpa [step2PathSeq] using hadj_r
    have hno_k : ¬ G.Adj (step2PathSeq u rPrev i ⟨i - 1, by omega⟩) rCurr := by
      have hlt : i - 1 < i := by omega
      have hsub : i - 1 + 1 = i := by omega
      simpa [step2PathSeq, hlt, hsub] using
        (hno_cov i hi1 (le_refl i) (.inr (.inr (.inl rfl)))).2
    have hadj_ℓ : G.Adj (step2PathSeq u rPrev i (⟨ℓ - 1, by omega⟩ : Fin i).castSucc) rCurr := by
      have hlt : ℓ - 1 < i := by omega
      have hsub : ℓ - 1 + 1 = ℓ := by omega
      simpa [step2PathSeq, hlt, hsub] using hℓadj
    have hflail := inducedPath_flail_e_free hE hpath hi6 hnot_mem hlast hno_k
      (i := ⟨ℓ - 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) hadj_ℓ
    rcases hflail with hm1 | hp1 | hm2
    · have hlt : ℓ - 1 - 1 < i := by omega
      have hsub : ℓ - 1 - 1 + 1 = ℓ - 1 := by omega
      simp only [step2PathSeq, hlt, ↓reduceIte, hsub] at hm1
      exact (hno_cov (ℓ - 1) (by omega) (by omega)
        (.inr (.inr (.inr (.inr (by omega)))))).2 hm1
    · have hlt : ℓ - 1 + 1 < i := by omega
      have hsub : ℓ - 1 + 1 + 1 = ℓ + 1 := by omega
      simp only [step2PathSeq, hlt, ↓reduceIte, hsub] at hp1
      exact (hno_cov (ℓ + 1) (by omega) (by omega)
        (.inr (.inr (.inr (.inr (by omega)))))).2 hp1
    · have hlt : ℓ - 1 - 2 < i := by omega
      have hsub : ℓ - 1 - 2 + 1 = ℓ - 2 := by omega
      simp only [step2PathSeq, hlt, ↓reduceIte, hsub] at hm2
      exact Nat.find_min hex (show ℓ - 2 < ℓ by omega) ⟨by omega, by omega, hm2⟩
  refine hpath.snoc (by simpa [step2PathSeq] using hadj_r) fun j ↦ ?_
  simp only [step2PathSeq, Fin.val_castSucc, j.2, ↓reduceIte]
  exact ⟨hne_u (j.1 + 1) (by omega) (by omega), hnadj_u (j.1 + 1) (by omega) (by omega)⟩

/-- **Step 2 capture theorem** for `(P_k, E)`-free graphs (`k ≥ 4`): starting from the stride-2
Step 1 configuration along an induced path `w 0, ..., w t` (`t ≤ k - 2`) with the robber on or
adjacent to some `w q` (`q ≤ t`), the `k / 2 + 3` cops force capture. -/
theorem eFree_step2_capture {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hE : G.IsInducedSubgraphFree eGraph) (hk : 4 ≤ k)
    {w : ℕ → V} {r₀ : V} (ht : t ≤ k - 2)
    (hw : IsInducedPathSeq G (t + 1) (fun a : Fin (t + 1) ↦ w a.1))
    (hqr : ∃ q ≤ t, G.IsStepOrStay (w q) r₀) :
    CopFirstCaptures G (step1Config w 2 (k / 2) t) r₀ := by
  by_cases hcap0 : ∃ c : StrategyCop (k / 2), G.IsStepOrStay (step1Config w 2 (k / 2) t c) r₀
  · obtain ⟨c, hc⟩ := hcap0
    exact CopFirstCaptures.of_step_to_robber c hc
  · push Not at hcap0
    obtain ⟨q, hqt_le, hqr₀⟩ := hqr
    have hw_adj : ∀ j < t, G.Adj (w j) (w (j + 1)) := fun j hj ↦ hw.adj_succ (by omega)
    have hno_cop : ∀ c : StrategyCop (k / 2), step1Config w 2 (k / 2) t c ≠ w q := by
      intro c heq
      exact hcap0 c (heq.symm ▸ hqr₀)
    have hq1 : 1 ≤ q := by
      by_contra hlt
      have hq0 : q = 0 := by omega
      subst hq0
      exact hno_cop .down (by simp)
    have hqt : q + 1 ≤ t := by
      by_contra hlt
      have hqe : q = t := by omega
      subst hqe
      exact hno_cop .up (by simp)
    have hpar : q % 2 ≠ t % 2 := by
      intro heq
      let j : Fin (k / 2) := ⟨(t - q) / 2, by omega⟩
      have hj : t - 2 * j.1 = q := by dsimp [j]; omega
      exact hno_cop (.path j) (by simp [hj])
    obtain ⟨lead, shadow, extra, hsl, hlead, hshadow, hne, hdist⟩ :=
      eFree_step2_arrival_bound hk ht hq1 hqt hpar
    have hadj_wq_r₀ : G.Adj (w q) r₀ := by
      rw [SimpleGraph.isStepOrStay_iff] at hqr₀
      rcases hqr₀ with rfl | hadj
      · exfalso
        have hstep_lead : G.IsStepOrStay (step1Config w 2 (k / 2) t lead) (w q) := by
          rw [step1Config_eq_step1Idx, hlead]
          exact SimpleGraph.IsStepOrStay.of_adj (hw_adj q (by omega)).symm
        exact hcap0 lead hstep_lead
      · exact hadj
    have hmain : ∀ (d i : ℕ), 1 ≤ i → i ≤ k - 2 → k - 2 - i = d →
        ∀ (u : ℕ → V) (rPrev rCurr : V),
          u 1 = w q →
          IsInducedPathSeq G (i + 1) (step2PathSeq u rPrev i) →
          G.Adj rPrev rCurr →
          CopFirstCaptures G (step2EConfig t q w u lead shadow extra i) rCurr := by
      intro d
      induction d with
      | zero =>
        intro i hi1 hik hdi u rPrev rCurr hu1 hpath hadj_r
        by_cases hcap : ∃ c : StrategyCop (k / 2),
            G.IsStepOrStay (step2EConfig t q w u lead shadow extra i c) rCurr
        · obtain ⟨c, hc⟩ := hcap
          exact CopFirstCaptures.of_step_to_robber c hc
        · push Not at hcap
          have hsnoc := step2_extend_inducedPath hE hk hi1 hik hu1 hsl hne hdist hpath hadj_r hcap
          have hik_eq : i + 2 = k := by omega
          subst hik_eq
          exact (not_isInducedPathSeq_of_free hPk hsnoc).elim
      | succ d' ih =>
        intro i hi1 hik hdi u rPrev rCurr hu1 hpath hadj_r
        by_cases hcap : ∃ c : StrategyCop (k / 2),
            G.IsStepOrStay (step2EConfig t q w u lead shadow extra i c) rCurr
        · obtain ⟨c, hc⟩ := hcap
          exact CopFirstCaptures.of_step_to_robber c hc
        · push Not at hcap
          have hsnoc := step2_extend_inducedPath hE hk hi1 hik hu1 hsl hne hdist hpath hadj_r hcap
          let u' : ℕ → V := Function.update u (i + 1) rPrev
          have hu'1 : u' 1 = w q := by
            dsimp only [u']
            rw [Function.update_of_ne (by omega), hu1]
          have hcfg_eq : step2EConfig t q w u lead shadow extra i =
              step2EConfig t q w u' lead shadow extra i :=
            step2EConfig_congr fun x hx1 hxi ↦ (Function.update_of_ne (by omega) rPrev u).symm
          have hu'_step : ∀ a, 1 ≤ a → a ≤ i → G.IsStepOrStay (u' a) (u' (a + 1)) := by
            intro a ha1 hai
            have hadj := hpath.adj_succ (a := a - 1) (by omega)
            have hlt1 : a - 1 < i := by omega
            have hsub1 : a - 1 + 1 = a := by omega
            by_cases hlt2 : a < i
            · simp only [step2PathSeq, hlt1, hlt2, ↓reduceIte, hsub1] at hadj
              dsimp only [u']
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact SimpleGraph.IsStepOrStay.of_adj hadj
            · have ha_eq : a = i := by omega
              subst ha_eq
              simp only [step2PathSeq, hlt1, hsub1, lt_self_iff_false, ↓reduceIte] at hadj
              dsimp only [u']
              rw [Function.update_of_ne (by omega), Function.update_self]
              exact SimpleGraph.IsStepOrStay.of_adj hadj
          have hleg : G.IsLegalCopStep (step2EConfig t q w u lead shadow extra i)
              (step2EConfig t q w u' lead shadow extra (i + 1)) := by
            rw [hcfg_eq]
            exact step2EConfig_legal hw_adj hq1 hqt hu'1 hu'_step hlead hshadow hdist
          refine CopFirstCaptures.of_step hleg fun rNext hr_next ↦ ?_
          rw [SimpleGraph.isStepOrStay_iff] at hr_next
          rcases hr_next with rfl | hadj_next
          · refine CopFirstCaptures.of_step_to_robber lead ?_
            rw [step2EConfig_lead t q w u' lead shadow extra (by omega)]
            dsimp only [u']
            rw [Function.update_self]
            exact SimpleGraph.IsStepOrStay.of_adj hadj_r
          · have hpath' : IsInducedPathSeq G ((i + 1) + 1) (step2PathSeq u' rCurr (i + 1)) := by
              rw [step2PathSeq_update_eq_snoc]
              exact hsnoc
            exact ih (i + 1) (by omega) (by omega) (by omega) u' rCurr rNext hu'1 hpath' hadj_next
    let u₀ : ℕ → V := fun _ ↦ w q
    have hcfg0 : step1Config w 2 (k / 2) t = step2EConfig t q w u₀ lead shadow extra 0 := by
      funext c
      exact (step2EConfig_zero t q w u₀ lead shadow extra c).symm
    rw [hcfg0]
    have hleg0 : G.IsLegalCopStep (step2EConfig t q w u₀ lead shadow extra 0)
        (step2EConfig t q w u₀ lead shadow extra 1) :=
      step2EConfig_legal hw_adj hq1 hqt rfl (fun a ha1 ha0 ↦ by omega) hlead hshadow hdist
    refine CopFirstCaptures.of_step hleg0 fun r₁ hr₀r₁ ↦ ?_
    rw [SimpleGraph.isStepOrStay_iff] at hr₀r₁
    rcases hr₀r₁ with rfl | hadj_r₁
    · refine CopFirstCaptures.of_step_to_robber lead ?_
      rw [step2EConfig_lead t q w u₀ lead shadow extra (le_refl 1)]
      exact SimpleGraph.IsStepOrStay.of_adj hadj_wq_r₀
    · have hpath1 : IsInducedPathSeq G 2 (step2PathSeq u₀ r₀ 1) := by
        rw [isInducedPathSeq_iff]
        refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
        · fin_cases a <;> fin_cases b <;> dsimp [step2PathSeq, u₀] at hab
          · rfl
          · exact (hadj_wq_r₀.ne hab).elim
          · exact (hadj_wq_r₀.ne hab.symm).elim
          · rfl
        · rw [SimpleGraph.pathGraph_adj]
          fin_cases a <;> fin_cases b <;> dsimp [step2PathSeq, u₀]
          · simp
          · exact iff_of_true hadj_wq_r₀ (by decide)
          · exact iff_of_true hadj_wq_r₀.symm (by decide)
          · simp
      exact hmain (k - 3) 1 (le_refl 1) (by omega) (by omega) u₀ r₀ r₁ rfl hpath1 hadj_r₁

/-- **Theorem 1.5** (`\label{Thm: E free}`): if `G` is a connected `(P_k, E)`-free graph, then
`c(G) ≤ ⌈(k - 1) / 2⌉ + 3`. -/
theorem theorem_1_5_e_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected)
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hE : G.IsInducedSubgraphFree eGraph) :
    G.copNumber ≤ (⌈((k : ℚ) - 1) / 2⌉₊ + 3 : ℕ) := by
  by_cases hk : k ≤ 3
  · exact (copNumber_le_one_of_pathGraph_three_free hconn hPk hk).trans (by
      exact_mod_cast (by omega : 1 ≤ ⌈((k : ℚ) - 1) / 2⌉₊ + 3))
  · have hk4 : 4 ≤ k := by omega
    rw [ceil_sub_one_div_two k]
    obtain ⟨w₀⟩ := hconn.nonempty
    refine copNumber_le_of_copFirst_equiv (finEquivStrategyCop (k / 2))
      (step1Config (fun _ ↦ w₀) 2 (k / 2) 0) ?_
    exact gyarfas_step1_capture hconn hPk (by omega) w₀ fun t w r ht hw hqr ↦
      eFree_step2_capture hPk hE hk4 ht hw hqr

/-- **Corollary** (Section 1 and Section 6 of `arXiv:2509.10941`): every connected
`(P_k, claw)`-free graph has cop number at most `⌈(k - 1) / 2⌉ + 3`, strengthening Liu's
`k - 3` bound. -/
theorem corollary_path_claw_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected)
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hclaw : G.IsInducedSubgraphFree clawGraph) :
    G.copNumber ≤ (⌈((k : ℚ) - 1) / 2⌉₊ + 3 : ℕ) :=
  theorem_1_5_e_free hconn hPk (isInducedSubgraphFree_eGraph_of_clawFree hclaw)

end MainTheorem

end Papers.arxiv_2509_10941
