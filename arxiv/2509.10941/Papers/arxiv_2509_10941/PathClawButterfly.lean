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
# Cop-Number Upper Bound for `(P_k, claw, butterfly, C_4, C_5)`-Free Graphs (`arXiv:2509.10941`)

This module formalizes Section 3 and Theorem 1.2 of Alexander Clow and Erin Meger,
*Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941`):

- Step 2 cop relabeling (`Step2Lead`, `step2Depart`) and transition schedule (`moveToward`,
  `step2Config`) migrating cops from the Step 1 induced path `w_0 ... w_t` onto the Step 2
  induced path `u_0 ... u_i`.
- `claim_1_cop_on_u0` (Claim 1): for every `i ≥ 3`, some cop occupies `u_0` both before and
  after turn `i + 1`.
- `claim_2_one_third_saturating` (Claim 2): for every `3 ≤ i ≤ 3 * (m - 1)`, the set of
  vertices on `u_0 ... u_i` occupied by cops before turn `i + 1` satisfies
  `IsOneThirdSaturating`.
- `claim_3_no_adj_last_two` (Claim 3): in a `(C_4, C_5)`-free graph, any vertex
  `v ∈ N(r_i) \ N[r_{i-1}]` is nonadjacent to both `u_i` and `u_{i-1}`.
- `claim_4_capture_of_neighbor` (Claim 4): in a `(claw, butterfly, C_4, C_5)`-free graph, if
  `i ≥ 3` and some vertex `v ∈ N(r_i) \ N[r_{i-1}]` has a neighbor on `u_0 ... u_i`, then the
  cops capture the robber by breaking formation on turn `i + 1`.
- `theorem_1_2_path_claw_butterfly_free` (Theorem 1.2): every connected
  `(P_k, claw, butterfly, C_4, C_5)`-free graph satisfies
  `c(G) ≤ ⌈(k - 1) / 3⌉ + 3`.

All results are proved under standard Lean axioms.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### 1. Step 2 Trajectory, Relabeling, and Legality -/

section Step2Schedule

/-- Index of each cop on the Step 1 path `w_0 ... w_t` at the end of Step 1. -/
def step1StartIdx {m : ℕ} (t : ℕ) : StrategyCop m → ℕ
  | .up => t
  | .down => 0
  | .ddown => 0
  | .path j => t - 3 * j.1

/-- Definitional expansion of `step1StartIdx`. -/
theorem step1StartIdx_def {m : ℕ} (t : ℕ) :
    step1StartIdx (m := m) t = fun
      | .up => t
      | .down => 0
      | .ddown => 0
      | .path j => t - 3 * j.1 := by
  funext c
  cases c <;> rfl

@[simp]
theorem step1StartIdx_up {m : ℕ} (t : ℕ) : step1StartIdx (m := m) t .up = t := by
  rw [step1StartIdx_def]

@[simp]
theorem step1StartIdx_down {m : ℕ} (t : ℕ) : step1StartIdx (m := m) t .down = 0 := by
  rw [step1StartIdx_def]

@[simp]
theorem step1StartIdx_ddown {m : ℕ} (t : ℕ) : step1StartIdx (m := m) t .ddown = 0 := by
  rw [step1StartIdx_def]

@[simp]
theorem step1StartIdx_path {m : ℕ} (t : ℕ) (j : Fin m) :
    step1StartIdx t (.path j) = t - 3 * j.1 := by
  rw [step1StartIdx_def]

private theorem step1StartIdx_le {m : ℕ} (t : ℕ) (c : StrategyCop m) :
    step1StartIdx t c ≤ t := by
  cases c <;> simp

private theorem step1Config_eq_startIdx {V : Type*} (w : ℕ → V) {m : ℕ} (t : ℕ)
    (c : StrategyCop m) : step1Config w 3 m t c = w (step1StartIdx t c) := by
  cases c <;> simp

/-- Deterministic 1-step walk from index `p` toward target index `a₀` along `w_0 ... w_t`,
stopping at `a₀` once reached. -/
def moveToward (a₀ p step : ℕ) : ℕ :=
  if p ≤ a₀ then min a₀ (p + step) else max a₀ (p - step)

/-- Definitional expansion of `moveToward`. -/
theorem moveToward_def (a₀ p step : ℕ) :
    moveToward a₀ p step = if p ≤ a₀ then min a₀ (p + step) else max a₀ (p - step) := by rfl

@[simp]
theorem moveToward_zero (a₀ p : ℕ) : moveToward a₀ p 0 = p := by
  rw [moveToward_def]
  split_ifs <;> omega

private theorem moveToward_le_of_le {a₀ p t : ℕ} (ha₀ : a₀ ≤ t) (hp : p ≤ t) (step : ℕ) :
    moveToward a₀ p step ≤ t := by
  rw [moveToward_def]
  split_ifs <;> omega

private theorem moveToward_eq_of_ge {a₀ p step : ℕ} (h1 : p ≤ a₀ + step) (h2 : a₀ ≤ p + step) :
    moveToward a₀ p step = a₀ := by
  rw [moveToward_def]
  split_ifs <;> omega

private theorem moveToward_step_diff (a₀ p step : ℕ) :
    moveToward a₀ p (step + 1) = moveToward a₀ p step ∨
    moveToward a₀ p (step + 1) = moveToward a₀ p step + 1 ∨
    moveToward a₀ p step = moveToward a₀ p (step + 1) + 1 := by
  rw [moveToward_def, moveToward_def]
  split_ifs <;> omega

/-- Canonical choice of lead cop `C` at distance `2` from the robber when entering Step 2:
`ddown` (at `w_0`), `top` (cop `C^0` at `w_t`), or an interior path cop `C^ℓ` (`0 < ℓ < m`). -/
inductive Step2Lead (m : ℕ) : Type
  | ddown : Step2Lead m
  | top : Step2Lead m
  | mid (ℓ : Fin m) (hℓ : 0 < ℓ.1) : Step2Lead m

/-- Starting index `a₀` on the Step 1 path `w_0 ... w_t` of the lead cop `u_0 = w a₀`. -/
def leadStartIdx {m : ℕ} (t : ℕ) : Step2Lead m → ℕ
  | .ddown => 0
  | .top => t
  | .mid ℓ _ => t - 3 * ℓ.1

/-- Definitional expansion of `leadStartIdx`. -/
theorem leadStartIdx_def {m : ℕ} (t : ℕ) :
    leadStartIdx (m := m) t = fun
      | .ddown => 0
      | .top => t
      | .mid ℓ _ => t - 3 * ℓ.1 := by
  funext l
  cases l <;> rfl

@[simp]
theorem leadStartIdx_ddown {m : ℕ} (t : ℕ) : leadStartIdx (m := m) t .ddown = 0 := by
  rw [leadStartIdx_def]

@[simp]
theorem leadStartIdx_top {m : ℕ} (t : ℕ) : leadStartIdx (m := m) t .top = t := by
  rw [leadStartIdx_def]

@[simp]
theorem leadStartIdx_mid {m : ℕ} (t : ℕ) (ℓ : Fin m) (hℓ : 0 < ℓ.1) :
    leadStartIdx t (.mid ℓ hℓ) = t - 3 * ℓ.1 := by
  rw [leadStartIdx_def]

private theorem leadStartIdx_le {m : ℕ} (t : ℕ) (lead : Step2Lead m) :
    leadStartIdx t lead ≤ t := by
  cases lead <;> simp

/-- The lead cop `𝒞^0` as an element of `StrategyCop m` (for `1 ≤ m`). -/
def leadCop {m : ℕ} (hm : 1 ≤ m) : Step2Lead m → StrategyCop m
  | .ddown => .ddown
  | .top => .path ⟨0, hm⟩
  | .mid ℓ _ => .path ℓ

/-- Definitional expansion of `leadCop`. -/
theorem leadCop_def {m : ℕ} (hm : 1 ≤ m) :
    leadCop hm = fun
      | .ddown => .ddown
      | .top => .path ⟨0, hm⟩
      | .mid ℓ _ => .path ℓ := by
  funext l
  cases l <;> rfl

private theorem step1StartIdx_leadCop {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (lead : Step2Lead m) :
    step1StartIdx t (leadCop hm lead) = leadStartIdx t lead := by
  cases lead <;> simp [leadCop_def]

/-- Departure turn `Option ℕ` of each cop from `u_0` onto the Step 2 path `u_0 u_1 ...`:
`some (3 * r)` assigns the cop to role `𝒞^r` (`0 ≤ r < m`), while `none` assigns a permanent
`u_0`-guard. -/
def step2Depart {m : ℕ} (lead : Step2Lead m) (c : StrategyCop m) : Option ℕ :=
  match lead, c with
  | .ddown, .ddown => some 0
  | .ddown, .down => none
  | .ddown, .up => none
  | .ddown, .path j => if j.1 = 0 then none else some (3 * (m - j.1))
  | .top, .path j => some (3 * j.1)
  | .top, _ => none
  | .mid ℓ _, .path j =>
    let M := min ℓ.1 (m - 1 - ℓ.1)
    if j.1 = ℓ.1 then some 0
    else if j.1 < ℓ.1 then
      let d := ℓ.1 - j.1
      if d ≤ M then some (3 * (2 * d - 1)) else some (3 * (M + d))
    else
      let d := j.1 - ℓ.1
      if d ≤ M then some (3 * (2 * d)) else some (3 * (M + d))
  | .mid _ _, _ => none

/-- Position of a single cop at Step 2 round `i` given its start index `p` and departure turn
`dep`. -/
def step2Pos {V : Type*} (w u : ℕ → V) (a₀ p : ℕ) (dep : Option ℕ) (i : ℕ) : V :=
  match dep with
  | some d => if d ≤ i then u (i - d) else w (moveToward a₀ p i)
  | none => w (moveToward a₀ p i)

/-- Definitional expansion of `step2Pos`. -/
theorem step2Pos_def {V : Type*} (w u : ℕ → V) (a₀ p : ℕ) (dep : Option ℕ) (i : ℕ) :
    step2Pos w u a₀ p dep i =
      match dep with
      | some d => if d ≤ i then u (i - d) else w (moveToward a₀ p i)
      | none => w (moveToward a₀ p i) := by rfl

/-- Step 2 cop configuration at round `i`, migrating all cops from `step1Config w 3 m t` toward
`u_0 = w (leadStartIdx t lead)` and then along `u_0, u_1, ...` at stride `3`. -/
def step2Config {V : Type*} {m : ℕ} (w u : ℕ → V) (t : ℕ) (lead : Step2Lead m) (i : ℕ) :
    StrategyCop m → V :=
  fun c ↦ step2Pos w u (leadStartIdx t lead) (step1StartIdx t c) (step2Depart lead c) i

/-- Definitional expansion of `step2Config`. -/
theorem step2Config_def {V : Type*} {m : ℕ} (w u : ℕ → V) (t : ℕ) (lead : Step2Lead m) (i : ℕ) :
    step2Config w u t lead i =
      fun c ↦ step2Pos w u (leadStartIdx t lead) (step1StartIdx t c) (step2Depart lead c) i := by
  rfl

@[simp]
theorem step2Config_apply {V : Type*} {m : ℕ} (w u : ℕ → V) (t : ℕ) (lead : Step2Lead m)
    (i : ℕ) (c : StrategyCop m) :
    step2Config w u t lead i c =
      step2Pos w u (leadStartIdx t lead) (step1StartIdx t c) (step2Depart lead c) i := by rfl

private theorem step2Depart_leadCop {m : ℕ} (hm : 1 ≤ m) (lead : Step2Lead m) :
    step2Depart lead (leadCop hm lead) = some 0 := by
  cases lead with
  | ddown => rfl
  | top => rfl
  | mid ℓ hℓ => simp [leadCop_def, step2Depart]

private theorem step2Config_leadCop {V : Type*} {m : ℕ} (hm : 1 ≤ m) (w u : ℕ → V) (t : ℕ)
    (lead : Step2Lead m) (i : ℕ) :
    step2Config w u t lead i (leadCop hm lead) = u i := by
  simp [step2Config_apply, step2Pos_def, step2Depart_leadCop hm lead]

private theorem step2Depart_dist_le {m t : ℕ} (ht : t ≤ 3 * m - 1) (lead : Step2Lead m)
    (c : StrategyCop m) {d : ℕ} (hd : step2Depart lead c = some d) :
    step1StartIdx t c ≤ leadStartIdx t lead + d ∧
    leadStartIdx t lead ≤ step1StartIdx t c + d := by
  cases lead with
  | ddown =>
    cases c with
    | up | down => simp [step2Depart] at hd
    | ddown =>
      simp only [step2Depart, Option.some.injEq] at hd
      subst hd
      simp
    | path j =>
      simp only [step2Depart] at hd
      split_ifs at hd with hj
      cases hd
      simp only [step1StartIdx_path, leadStartIdx_ddown]
      omega
  | top =>
    cases c with
    | up | down | ddown => simp [step2Depart] at hd
    | path j =>
      simp only [step2Depart, Option.some.injEq] at hd
      subst hd
      simp only [step1StartIdx_path, leadStartIdx_top]
      omega
  | mid ℓ hℓ =>
    cases c with
    | up | down | ddown => simp [step2Depart] at hd
    | path j =>
      simp only [step2Depart] at hd
      simp only [step1StartIdx_path, leadStartIdx_mid]
      split_ifs at hd <;> cases hd <;> omega

private theorem step2Config_zero {V : Type*} {m t : ℕ} (ht : t ≤ 3 * m - 1)
    {w u : ℕ → V} {lead : Step2Lead m} (hu0 : u 0 = w (leadStartIdx t lead)) :
    step2Config w u t lead 0 = step1Config w 3 m t := by
  funext c
  rw [step2Config_apply, step2Pos_def, step1Config_eq_startIdx]
  cases hdep : step2Depart lead c with
  | none => simp
  | some d =>
    dsimp only
    split_ifs with hd
    · have hd0 : d = 0 := by omega
      subst hd0
      have hdist := step2Depart_dist_le ht lead c hdep
      have hidx : step1StartIdx t c = leadStartIdx t lead := by omega
      simp [hu0, hidx]
    · simp

private theorem step2Config_congr {V : Type*} {m t : ℕ} {w u₁ u₂ : ℕ → V}
    {lead : Step2Lead m} {i : ℕ} (hu : ∀ a ≤ i, u₁ a = u₂ a) :
    step2Config w u₁ t lead i = step2Config w u₂ t lead i := by
  funext c
  simp only [step2Config_apply, step2Pos_def]
  cases step2Depart lead c with
  | none => rfl
  | some d =>
    dsimp only
    split_ifs with hd
    · exact hu (i - d) (Nat.sub_le i d)
    · rfl

private theorem isStepOrStay_of_moveToward {V : Type*} {G : SimpleGraph V} {w : ℕ → V}
    {t a₀ p step : ℕ} (ha₀ : a₀ ≤ t) (hp : p ≤ t)
    (hw : ∀ a < t, G.Adj (w a) (w (a + 1))) :
    G.IsStepOrStay (w (moveToward a₀ p step)) (w (moveToward a₀ p (step + 1))) := by
  have h1 := moveToward_le_of_le ha₀ hp step
  have h2 := moveToward_le_of_le ha₀ hp (step + 1)
  rcases moveToward_step_diff a₀ p step with heq | hinc | hdec
  · rw [heq]; exact G.isStepOrStay_refl _
  · rw [hinc]; exact SimpleGraph.IsStepOrStay.of_adj (hw _ (by omega))
  · rw [hdec]; exact SimpleGraph.IsStepOrStay.of_adj (hw _ (by omega)).symm

private theorem step2Config_legal {V : Type*} {G : SimpleGraph V} {m t i : ℕ}
    (ht : t ≤ 3 * m - 1) {w u : ℕ → V} {lead : Step2Lead m}
    (hu0 : u 0 = w (leadStartIdx t lead))
    (hw : ∀ a < t, G.Adj (w a) (w (a + 1)))
    (hu : ∀ a ≤ i, G.IsStepOrStay (u a) (u (a + 1))) :
    G.IsLegalCopStep (step2Config w u t lead i) (step2Config w u t lead (i + 1)) := by
  rw [SimpleGraph.isLegalCopStep_iff]
  intro c
  simp only [step2Config_apply, step2Pos_def]
  cases hdep : step2Depart lead c with
  | none =>
    exact isStepOrStay_of_moveToward (leadStartIdx_le t lead) (step1StartIdx_le t c) hw
  | some d =>
    dsimp only
    split_ifs with h1 h2
    · have hsub : i + 1 - d = i - d + 1 := by omega
      rw [hsub]
      exact hu (i - d) (Nat.sub_le i d)
    · omega
    · have hd_eq : i + 1 = d := by omega
      have hdist := step2Depart_dist_le ht lead c hdep
      have hmt : moveToward (leadStartIdx t lead) (step1StartIdx t c) (i + 1) =
          leadStartIdx t lead :=
        moveToward_eq_of_ge (by omega) (by omega)
      have h0 : i + 1 - d = 0 := by omega
      have hu0_eq : u (i + 1 - d) =
          w (moveToward (leadStartIdx t lead) (step1StartIdx t c) (i + 1)) := by
        rw [h0, hu0, hmt]
      rw [hu0_eq]
      exact isStepOrStay_of_moveToward (leadStartIdx_le t lead) (step1StartIdx_le t c) hw
    · exact isStepOrStay_of_moveToward (leadStartIdx_le t lead) (step1StartIdx_le t c) hw

private theorem exists_cop_depart {m : ℕ} (lead : Step2Lead m) (r : Fin m) :
    ∃ c : StrategyCop m, step2Depart lead c = some (3 * r.1) := by
  cases lead with
  | ddown =>
    by_cases hr0 : r.1 = 0
    · exact ⟨.ddown, by simp [step2Depart, hr0]⟩
    · refine ⟨.path ⟨m - r.1, by omega⟩, ?_⟩
      simp only [step2Depart]
      have hne : m - r.1 ≠ 0 := by omega
      simp [hne]
      omega
  | top =>
    exact ⟨.path r, by simp [step2Depart]⟩
  | mid ℓ hℓ =>
    let M := min ℓ.1 (m - 1 - ℓ.1)
    by_cases hr0 : r.1 = 0
    · exact ⟨.path ℓ, by simp [step2Depart, hr0]⟩
    · by_cases hrM : r.1 ≤ 2 * M
      · by_cases hodd : r.1 % 2 = 1
        · let d := (r.1 + 1) / 2
          refine ⟨.path ⟨ℓ.1 - d, by omega⟩, ?_⟩
          simp only [step2Depart]
          split_ifs <;> simp only [Option.some.injEq] <;> omega
        · let d := r.1 / 2
          refine ⟨.path ⟨ℓ.1 + d, by omega⟩, ?_⟩
          simp only [step2Depart]
          split_ifs <;> simp only [Option.some.injEq] <;> omega
      · let d := r.1 - M
        by_cases hside : ℓ.1 ≤ m - 1 - ℓ.1
        · refine ⟨.path ⟨ℓ.1 + d, by omega⟩, ?_⟩
          simp only [step2Depart]
          split_ifs <;> simp only [Option.some.injEq] <;> omega
        · refine ⟨.path ⟨ℓ.1 - d, by omega⟩, ?_⟩
          simp only [step2Depart]
          split_ifs <;> simp only [Option.some.injEq] <;> omega

end Step2Schedule

/-! ### 2. Claims 1 and 2 (Stationary `u_0`-Guard and `1/3`-Saturation) -/

section ClaimsOneTwo

/-- **Claim 1** (Section 3 of `arXiv:2509.10941`): for all `i ≥ 3` before the cops move on turn
`i + 1`, there is a cop occupying `u_0` that remains on `u_0` during turn `i + 1`. -/
theorem claim_1_cop_on_u0 {V : Type*} {m t i : ℕ} (ht : t ≤ 3 * m - 1) (hi : 3 ≤ i)
    {w u : ℕ → V} {lead : Step2Lead m} (hu0 : u 0 = w (leadStartIdx t lead)) :
    ∃ c : StrategyCop m,
      step2Config w u t lead i c = u 0 ∧ step2Config w u t lead (i + 1) c = u 0 := by
  cases lead with
  | ddown =>
    refine ⟨.down, ?_, ?_⟩ <;>
      simp [step2Config_apply, step2Pos_def, step2Depart, hu0, moveToward_def]
  | top =>
    refine ⟨.up, ?_, ?_⟩ <;>
      simp [step2Config_apply, step2Pos_def, step2Depart, hu0, moveToward_def]
  | mid ℓ hℓ =>
    let M := min ℓ.1 (m - 1 - ℓ.1)
    by_cases hM0 : M = 0
    · refine ⟨.down, ?_, ?_⟩
      · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_down,
          leadStartIdx_mid, hu0]
        rw [moveToward_eq_of_ge (by omega) (by omega)]
      · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_down,
          leadStartIdx_mid, hu0]
        rw [moveToward_eq_of_ge (by omega) (by omega)]
    · by_cases hiM : 3 * M + 2 ≤ i
      · by_cases hside : ℓ.1 ≤ m - 1 - ℓ.1
        · refine ⟨.up, ?_, ?_⟩
          · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_up,
              leadStartIdx_mid, hu0]
            rw [moveToward_eq_of_ge (by omega) (by omega)]
          · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_up,
              leadStartIdx_mid, hu0]
            rw [moveToward_eq_of_ge (by omega) (by omega)]
        · refine ⟨.down, ?_, ?_⟩
          · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_down,
              leadStartIdx_mid, hu0]
            rw [moveToward_eq_of_ge (by omega) (by omega)]
          · simp only [step2Config_apply, step2Pos_def, step2Depart, step1StartIdx_down,
              leadStartIdx_mid, hu0]
            rw [moveToward_eq_of_ge (by omega) (by omega)]
      · let d := i / 3
        have hd1 : 1 ≤ d := by omega
        have hdM : d ≤ M := by omega
        let j : Fin m := ⟨ℓ.1 + d, by omega⟩
        have hdep : step2Depart (.mid ℓ hℓ) (.path j) = some (3 * (2 * d)) := by
          simp only [step2Depart, j]
          split_ifs <;> simp only [Option.some.injEq] <;> omega
        refine ⟨.path j, ?_, ?_⟩
        · simp only [step2Config_apply, step2Pos_def, hdep, step1StartIdx_path,
            leadStartIdx_mid, hu0, j]
          rw [ite_eq_right_iff.mpr (by omega)]
          rw [moveToward_eq_of_ge (by omega) (by omega)]
        · simp only [step2Config_apply, step2Pos_def, hdep, step1StartIdx_path,
            leadStartIdx_mid, hu0, j]
          split_ifs with hle
          · have hzero : i + 1 - 3 * (2 * d) = 0 := by omega
            rw [hzero, hu0, leadStartIdx_mid]
          · rw [moveToward_eq_of_ge (by omega) (by omega)]

/-- **Claim 2** (Section 3 of `arXiv:2509.10941`): for all `3 ≤ i ≤ 3 * (m - 1)`, the subset of
vertices on `u_0 ... u_i` occupied by cops before turn `i + 1` `1/3`-saturates the path. -/
theorem claim_2_one_third_saturating {V : Type*} {m t i : ℕ} (ht : t ≤ 3 * m - 1)
    (hi3 : 3 ≤ i) (hi_hi : i ≤ 3 * (m - 1)) {w u : ℕ → V} {lead : Step2Lead m}
    (hu0 : u 0 = w (leadStartIdx t lead)) :
    IsOneThirdSaturating
      {a : Fin (i + 1) | ∃ c : StrategyCop m, step2Config w u t lead i c = u a.1} := by
  have hmod : ∀ (x : ℕ) (hx : x ≤ i), (i - x) % 3 = 0 →
      ∃ c : StrategyCop m, step2Config w u t lead i c = u x := by
    intro x hx hdiv
    let r : Fin m := ⟨(i - x) / 3, by omega⟩
    obtain ⟨c, hc⟩ := exists_cop_depart lead r
    refine ⟨c, ?_⟩
    simp only [step2Config_apply, step2Pos_def, hc, r]
    rw [ite_eq_left_iff.mpr (by omega)]
    congr 1
    omega
  rw [isOneThirdSaturating_iff]
  intro a ha
  by_cases ha0 : a = 0
  · left
    obtain ⟨c, hc, -⟩ := claim_1_cop_on_u0 ht hi3 hu0
    exact ⟨c, by simpa [ha0] using hc⟩
  · by_cases h0 : (i - a) % 3 = 0
    · left
      exact hmod a (by omega) h0
    · by_cases h1 : (i - (a + 1)) % 3 = 0
      · right; left
        exact hmod (a + 1) (by omega) h1
      · right; right
        have hrem : (i - a) % 3 = 2 := by omega
        refine ⟨by omega, by omega, hmod (a - 1) (by omega) (by omega),
          hmod (a + 2) (by omega) (by omega)⟩

end ClaimsOneTwo

/-! ### 3. Induced Path Extension `snoc2` and Claims 3 & 4 -/

section ClaimsThreeFour

/-- The `(i + 3)`-vertex sequence `u_0, ..., u_i, r_prev, r` tracked throughout Step 2. -/
def snoc2 {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r : V) (a : Fin (i + 3)) : V :=
  if a.1 ≤ i then u a.1 else if a.1 = i + 1 then r_prev else r

/-- Definitional expansion of `snoc2`. -/
theorem snoc2_def {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r : V) :
    snoc2 u i r_prev r =
      fun a : Fin (i + 3) ↦ if a.1 ≤ i then u a.1 else if a.1 = i + 1 then r_prev else r := by
  rfl

@[simp]
theorem snoc2_apply_le {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r : V) (a : Fin (i + 3))
    (ha : a.1 ≤ i) : snoc2 u i r_prev r a = u a.1 := by
  simp [snoc2_def, ha]

@[simp]
theorem snoc2_penult {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r : V) :
    snoc2 u i r_prev r ⟨i + 1, by omega⟩ = r_prev := by
  simp [snoc2_def]

@[simp]
theorem snoc2_last {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r : V) :
    snoc2 u i r_prev r (Fin.last (i + 2)) = r := by
  simp [snoc2_def]

private theorem snoc2_update_eq_snoc {V : Type*} (u : ℕ → V) (i : ℕ) (r_prev r r' : V) :
    snoc2 (Function.update u (i + 1) r_prev) (i + 1) r r' =
      Fin.snoc (snoc2 u i r_prev r) r' := by
  funext a
  refine Fin.lastCases ?_ (fun b ↦ ?_) a
  · simp [snoc2_def]
  · simp only [Fin.snoc_castSucc, snoc2_def, Fin.val_castSucc]
    by_cases hb : b.1 ≤ i
    · have hne : b.1 ≠ i + 1 := by omega
      simp [hb, Nat.le_succ_of_le hb, Function.update_of_ne hne]
    · by_cases hb1 : b.1 = i + 1
      · simp [hb1]
      · have hb2 : b.1 = i + 2 := by omega
        simp [hb2]

private theorem not_mem_range_snoc2 {V : Type*} {G : SimpleGraph V} {i : ℕ}
    {u : ℕ → V} {r_prev r v : V}
    (hpath : IsInducedPathSeq G (i + 3) (snoc2 u i r_prev r))
    (hvr : G.Adj r v) (hv_ne : v ≠ r_prev) :
    v ∉ Set.range (snoc2 u i r_prev r) := by
  rintro ⟨a, ha⟩
  by_cases ha_le : a.1 ≤ i
  · rw [snoc2_apply_le _ _ _ _ a ha_le] at ha
    have hna : ¬ G.Adj (snoc2 u i r_prev r a) (snoc2 u i r_prev r (Fin.last (i + 2))) :=
      hpath.not_adj_of_two_le (by simp; omega)
    rw [snoc2_apply_le _ _ _ _ a ha_le, snoc2_last, ha] at hna
    exact hna hvr.symm
  · by_cases ha1 : a.1 = i + 1
    · have hEq : a = ⟨i + 1, by omega⟩ := Fin.ext ha1
      rw [hEq, snoc2_penult] at ha
      exact hv_ne ha.symm
    · have hEq : a = Fin.last (i + 2) := Fin.ext (by simp; omega)
      rw [hEq, snoc2_last] at ha
      exact hvr.ne ha

private theorem isInducedPathSeq_snoc2_succ {V : Type*} {G : SimpleGraph V} {i : ℕ}
    {u : ℕ → V} {r_prev r r' : V}
    (hpath : IsInducedPathSeq G (i + 3) (snoc2 u i r_prev r))
    (hrr' : G.Adj r r') (hr'_ne : r' ≠ r_prev) (hr'_nadj : ¬ G.Adj r_prev r')
    (hr'_u : ∀ a ≤ i, ¬ G.Adj (u a) r') :
    IsInducedPathSeq G (i + 4) (snoc2 (Function.update u (i + 1) r_prev) (i + 1) r r') := by
  rw [snoc2_update_eq_snoc]
  have hnot_mem := not_mem_range_snoc2 hpath hrr' hr'_ne
  refine hpath.snoc (by simpa [snoc2_last] using hrr') fun j ↦ ?_
  refine ⟨fun h ↦ hnot_mem ⟨j.castSucc, h.symm⟩, ?_⟩
  by_cases hj : j.1 ≤ i
  · rw [snoc2_apply_le _ _ _ _ j.castSucc hj]
    exact hr'_u j.1 hj
  · have hEq : j.castSucc = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hEq, snoc2_penult]
    exact hr'_nadj

/-- **Claim 3** (Section 3 of `arXiv:2509.10941`): in a `(C_4, C_5)`-free graph, if
`u_0 ... u_i r_{i-1} r_i` (`i ≥ 1`) is an induced path and `v ∈ N(r_i) \ N[r_{i-1}]`, then `v`
is nonadjacent to both `u_i` and `u_{i-1}`. -/
theorem claim_3_no_adj_last_two {V : Type*} {G : SimpleGraph V}
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    {i : ℕ} (hi : 1 ≤ i) {u : ℕ → V} {r_prev r v : V}
    (hpath : IsInducedPathSeq G (i + 3) (snoc2 u i r_prev r))
    (hvr : G.Adj r v) (hv_ne : v ≠ r_prev) (hv_nadj : ¬ G.Adj r_prev v) :
    ¬ G.Adj (u i) v ∧ ¬ G.Adj (u (i - 1)) v := by
  have hnot_mem := not_mem_range_snoc2 hpath hvr hv_ne
  have hui_rp : G.Adj (u i) r_prev := by
    have h := hpath.adj_succ (a := i) (by omega)
    simpa [snoc2_apply_le, snoc2_penult] using h
  have hrp_r : G.Adj r_prev r := by
    have h := hpath.adj_succ (a := i + 1) (by omega)
    have hlast : (⟨i + 2, by omega⟩ : Fin (i + 3)) = Fin.last (i + 2) := Fin.ext (by simp)
    simpa [snoc2_penult, hlast, snoc2_last] using h
  have hna_ui_r : ¬ G.Adj (u i) r := by
    have h := hpath.not_adj_of_two_le (a := ⟨i, by omega⟩) (b := Fin.last (i + 2)) (by simp)
    simpa [snoc2_apply_le, snoc2_last] using h
  have hne_ui_r : u i ≠ r := by
    have h := hpath.ne_of_ne (a := ⟨i, by omega⟩) (b := Fin.last (i + 2))
      (by intro h; have := congrArg Fin.val h; simp at this)
    simpa [snoc2_apply_le, snoc2_last] using h
  have hna_ui_v : ¬ G.Adj (u i) v := fun hui_v ↦
    not_isInducedSubgraphFree_cycleGraph_four
      hui_rp hrp_r hvr hui_v.symm hna_ui_r hv_nadj hne_ui_r hv_ne.symm hC4
  refine ⟨hna_ui_v, fun huim_v ↦ ?_⟩
  have huim_ui : G.Adj (u (i - 1)) (u i) := by
    have h := hpath.adj_succ (a := i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    simpa [snoc2_apply_le, heq] using h
  have hna_uim_rp : ¬ G.Adj (u (i - 1)) r_prev := by
    have h := hpath.not_adj_of_two_le (a := ⟨i - 1, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (by dsimp; omega)
    simpa [snoc2_apply_le, snoc2_penult] using h
  have hna_uim_r : ¬ G.Adj (u (i - 1)) r := by
    have h := hpath.not_adj_of_two_le (a := ⟨i - 1, by omega⟩) (b := Fin.last (i + 2)) (by simp)
    simpa [snoc2_apply_le, snoc2_last] using h
  have hne_uim_rp : u (i - 1) ≠ r_prev := by
    have h := hpath.ne_of_ne (a := ⟨i - 1, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    simpa [snoc2_apply_le, snoc2_penult] using h
  have hne_uim_r : u (i - 1) ≠ r := by
    have h := hpath.ne_of_ne (a := ⟨i - 1, by omega⟩) (b := Fin.last (i + 2))
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    simpa [snoc2_apply_le, snoc2_last] using h
  have hne_ui_v : u i ≠ v := fun heq ↦
    hnot_mem ⟨⟨i, by omega⟩, by simpa [snoc2_apply_le] using heq⟩
  exact not_isInducedSubgraphFree_cycleGraph_five
    huim_ui hui_rp hrp_r hvr huim_v.symm
    hna_uim_rp hna_uim_r hna_ui_r hna_ui_v hv_nadj
    hne_uim_rp hne_uim_r hne_ui_r hne_ui_v hv_ne.symm hC5

/-- **Claim 4** (Section 3 of `arXiv:2509.10941`): in a `(claw, butterfly, C_4, C_5)`-free
graph, if `3 ≤ i ≤ 3 * (m - 1)` and some vertex `v ∈ N(r_i) \ N[r_{i-1}]` has a neighbor on
`u_0 ... u_i`, then the cops capture the robber from `step2Config w u t lead i` by breaking
formation on turn `i + 1`. -/
theorem claim_4_capture_of_neighbor {V : Type*} {G : SimpleGraph V}
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph)
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    {m t i : ℕ} (hm : 1 ≤ m) (ht : t ≤ 3 * m - 1) (hi3 : 3 ≤ i) (hi_hi : i ≤ 3 * (m - 1))
    {w u : ℕ → V} {lead : Step2Lead m}
    (hu0 : u 0 = w (leadStartIdx t lead))
    {r_prev r v : V}
    (hpath : IsInducedPathSeq G (i + 3) (snoc2 u i r_prev r))
    (hvr : G.Adj r v) (hv_ne : v ≠ r_prev) (hv_nadj : ¬ G.Adj r_prev v)
    (hv_u : ∃ ℓ ≤ i, G.Adj (u ℓ) v) :
    CopFirstCaptures G (step2Config w u t lead i) r := by
  let c₀ : StrategyCop m := leadCop hm lead
  have hc₀_pos : step2Config w u t lead i c₀ = u i := step2Config_leadCop hm w u t lead i
  have hui_rp : G.Adj (u i) r_prev := by
    have h := hpath.adj_succ (a := i) (by omega)
    simpa [snoc2_apply_le, snoc2_penult] using h
  have hrp_r : G.Adj r_prev r := by
    have h := hpath.adj_succ (a := i + 1) (by omega)
    have hlast : (⟨i + 2, by omega⟩ : Fin (i + 3)) = Fin.last (i + 2) := Fin.ext (by simp)
    simpa [snoc2_penult, hlast, snoc2_last] using h
  have hnot_mem := not_mem_range_snoc2 hpath hvr hv_ne
  obtain ⟨hna_ui_v, hna_uim_v⟩ :=
    claim_3_no_adj_last_two hC4 hC5 (by omega) hpath hvr hv_ne hv_nadj
  by_cases hcop_v : ∃ c : StrategyCop m, G.IsStepOrStay (step2Config w u t lead i c) v
  · obtain ⟨c, hc⟩ := hcop_v
    have hc_ne : c ≠ c₀ := by
      intro heq
      rw [heq, hc₀_pos, SimpleGraph.isStepOrStay_iff] at hc
      rcases hc with heq' | hadj
      · exact hnot_mem ⟨⟨i, by omega⟩, by simpa [snoc2_apply_le] using heq'⟩
      · exact hna_ui_v hadj
    let cfg' : StrategyCop m → V := fun x ↦
      if x = c₀ then r_prev else if x = c then v else step2Config w u t lead i x
    have hleg : G.IsLegalCopStep (step2Config w u t lead i) cfg' := by
      rw [SimpleGraph.isLegalCopStep_iff]
      intro x
      by_cases hx0 : x = c₀
      · subst hx0
        rw [hc₀_pos]
        simpa [cfg'] using SimpleGraph.IsStepOrStay.of_adj hui_rp
      · by_cases hxc : x = c
        · subst hxc
          simpa [cfg', hx0] using hc
        · simp [cfg', hx0, hxc]
    refine CopFirstCaptures.of_step hleg fun r' hrr' ↦ ?_
    by_cases hcap0 : G.IsStepOrStay r_prev r'
    · exact CopFirstCaptures.of_step_to_robber c₀ (by simpa [cfg'] using hcap0)
    · by_cases hcapc : G.IsStepOrStay v r'
      · exact CopFirstCaptures.of_step_to_robber c (by simpa [cfg', hc_ne] using hcapc)
      · exfalso
        rw [SimpleGraph.isStepOrStay_iff] at hcap0 hcapc hrr'
        push Not at hcap0 hcapc
        rcases hrr' with rfl | hrr'_adj
        · exact hcap0.2 hrp_r
        · exact not_isInducedSubgraphFree_claw hrp_r.symm hvr hrr'_adj
            hv_nadj hcap0.2 hcapc.2 hv_ne.symm hcap0.1 hcapc.1 hclaw
  · push Not at hcop_v
    obtain ⟨ℓ, hℓ_le, hℓ_adj⟩ := hv_u
    have hℓ_pos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      obtain ⟨cu, hcu, -⟩ := claim_1_cop_on_u0 ht hi3 hu0
      exact hcop_v cu (hcu ▸ SimpleGraph.IsStepOrStay.of_adj hℓ_adj)
    have hℓ_le2 : ℓ ≤ i - 2 := by
      by_contra hgt
      have hcases : ℓ = i ∨ ℓ = i - 1 := by omega
      rcases hcases with rfl | rfl
      · exact hna_ui_v hℓ_adj
      · exact hna_uim_v hℓ_adj
    have hflail1 := inducedPath_flail_claw hclaw hpath (k := i + 2) (by omega)
      hnot_mem (by simpa [snoc2_last] using hvr)
      (i := ⟨ℓ, by omega⟩) hℓ_pos (by dsimp; omega)
      (by simpa [snoc2_apply_le, hℓ_le] using hℓ_adj)
    have hflail1' : G.Adj (u (ℓ - 1)) v ∨ G.Adj (u (ℓ + 1)) v := by
      simpa [snoc2_apply_le, show ℓ - 1 ≤ i by omega, show ℓ + 1 ≤ i by omega] using hflail1
    have hna_im3_v : ¬ G.Adj (u (i - 3)) v := by
      intro hadj
      obtain ⟨c₁, hc₁⟩ := exists_cop_depart lead ⟨1, by omega⟩
      have hpos : step2Config w u t lead i c₁ = u (i - 3) := by
        simp [step2Config_apply, step2Pos_def, hc₁, hi3]
      exact hcop_v c₁ (hpos ▸ SimpleGraph.IsStepOrStay.of_adj hadj)
    have hℓ_le4 : ℓ ≤ i - 4 := by
      by_contra hgt
      have hcases : ℓ = i - 3 ∨ ℓ = i - 2 := by omega
      rcases hcases with rfl | rfl
      · exact hna_im3_v hℓ_adj
      · rcases hflail1' with hm1 | hp1
        · exact hna_im3_v (by simpa [show i - 2 - 1 = i - 3 by omega] using hm1)
        · exact hna_uim_v (by simpa [show i - 2 + 1 = i - 1 by omega] using hp1)
    have hp_ex : ∃ p : ℕ, 1 ≤ p ∧ p ≤ i - 4 ∧ G.Adj (u (p - 1)) v ∧ G.Adj (u p) v := by
      rcases hflail1' with hm1 | hp1
      · exact ⟨ℓ, hℓ_pos, hℓ_le4, hm1, hℓ_adj⟩
      · have hne : ℓ + 1 ≠ i - 3 := fun heq ↦ hna_im3_v (heq ▸ hp1)
        exact ⟨ℓ + 1, by omega, by omega, by simpa using hℓ_adj, hp1⟩
    obtain ⟨p, hp1, hp_le, hpm_adj, hp_adj⟩ := hp_ex
    have hsat := claim_2_one_third_saturating ht hi3 hi_hi hu0
    rw [isOneThirdSaturating_iff] at hsat
    have hnot_pm : (⟨p - 1, by omega⟩ : Fin (i + 1)) ∉
        {a : Fin (i + 1) | ∃ c : StrategyCop m, step2Config w u t lead i c = u a.1} := by
      rintro ⟨c, hc⟩
      exact hcop_v c (hc ▸ SimpleGraph.IsStepOrStay.of_adj hpm_adj)
    have hnot_p : (⟨p, by omega⟩ : Fin (i + 1)) ∉
        {a : Fin (i + 1) | ∃ c : StrategyCop m, step2Config w u t lead i c = u a.1} := by
      rintro ⟨c, hc⟩
      exact hcop_v c (hc ▸ SimpleGraph.IsStepOrStay.of_adj hp_adj)
    have hsat_p := hsat (p - 1) (by omega)
    have hp_sub_add : p - 1 + 1 = p := by omega
    rcases hsat_p with hmem1 | hmem2 | ⟨hp2, hle_i, ⟨cA, hcA⟩, ⟨cB, hcB⟩⟩
    · exact (hnot_pm hmem1).elim
    · exact (hnot_p (by simpa [hp_sub_add] using hmem2)).elim
    · dsimp only at hcA hcB
      have hA_eq : p - 1 - 1 = p - 2 := by omega
      have hB_eq : p - 1 + 2 = p + 1 := by omega
      rw [hA_eq] at hcA
      rw [hB_eq] at hcB
      have hne_AB : cA ≠ cB := by
        intro heq
        have hEq : u (p - 2) = u (p + 1) := hcA.symm.trans (heq ▸ hcB)
        have hfin := hpath.ne_of_ne (a := ⟨p - 2, by omega⟩) (b := ⟨p + 1, by omega⟩)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [snoc2_apply_le _ _ _ _ _ (by dsimp; omega),
            snoc2_apply_le _ _ _ _ _ (by dsimp; omega)] at hfin
        exact hfin hEq
      have hne_A0 : cA ≠ c₀ := by
        intro heq
        have hEq : u (p - 2) = u i := hcA.symm.trans (heq ▸ hc₀_pos)
        have hfin := hpath.ne_of_ne (a := ⟨p - 2, by omega⟩) (b := ⟨i, by omega⟩)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [snoc2_apply_le _ _ _ _ _ (by dsimp; omega),
            snoc2_apply_le _ _ _ _ _ (by dsimp; omega)] at hfin
        exact hfin hEq
      have hne_B0 : cB ≠ c₀ := by
        intro heq
        have hEq : u (p + 1) = u i := hcB.symm.trans (heq ▸ hc₀_pos)
        have hfin := hpath.ne_of_ne (a := ⟨p + 1, by omega⟩) (b := ⟨i, by omega⟩)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [snoc2_apply_le _ _ _ _ _ (by dsimp; omega),
            snoc2_apply_le _ _ _ _ _ (by dsimp; omega)] at hfin
        exact hfin hEq
      have hA_adj : G.Adj (u (p - 2)) (u (p - 1)) := by
        have h := hpath.adj_succ (a := p - 2) (by omega)
        have h1 : p - 2 + 1 = p - 1 := by omega
        simpa [snoc2_apply_le, show p - 2 ≤ i by omega, show p - 1 ≤ i by omega, h1] using h
      have hB_adj : G.Adj (u (p + 1)) (u p) := by
        have h := hpath.adj_succ (a := p) (by omega)
        simpa [snoc2_apply_le, show p ≤ i by omega, show p + 1 ≤ i by omega] using h.symm
      let cfg' : StrategyCop m → V := fun x ↦
        if x = c₀ then r_prev
        else if x = cA then u (p - 1)
        else if x = cB then u p
        else step2Config w u t lead i x
      have hleg : G.IsLegalCopStep (step2Config w u t lead i) cfg' := by
        rw [SimpleGraph.isLegalCopStep_iff]
        intro x
        by_cases hx0 : x = c₀
        · subst hx0
          rw [hc₀_pos]
          simpa [cfg'] using SimpleGraph.IsStepOrStay.of_adj hui_rp
        · by_cases hxA : x = cA
          · subst hxA
            rw [hcA]
            simpa [cfg', hx0] using SimpleGraph.IsStepOrStay.of_adj hA_adj
          · by_cases hxB : x = cB
            · subst hxB
              rw [hcB]
              simpa [cfg', hx0, hxA] using SimpleGraph.IsStepOrStay.of_adj hB_adj
            · simp [cfg', hx0, hxA, hxB]
      refine CopFirstCaptures.of_step hleg fun r' hrr' ↦ ?_
      by_cases hcap0 : G.IsStepOrStay r_prev r'
      · exact CopFirstCaptures.of_step_to_robber c₀ (by simpa [cfg'] using hcap0)
      · rw [SimpleGraph.isStepOrStay_iff] at hcap0 hrr'
        push Not at hcap0
        rcases hrr' with rfl | hrr'_adj
        · exact (hcap0.2 hrp_r).elim
        · have hr'_not_mem := not_mem_range_snoc2 hpath hrr'_adj hcap0.1.symm
          have hflail2 := inducedPath_flail_claw_butterfly hclaw hbfly hpath (k := i + 2)
            (by omega) hnot_mem hr'_not_mem
            (by simpa [snoc2_last] using hvr) (by simpa [snoc2_last] using hrr'_adj)
            (by simpa [snoc2_penult] using hv_nadj) (by simpa [snoc2_penult] using hcap0.2)
            (i := ⟨p, by omega⟩) hp1
            (by simpa [snoc2_apply_le, show p ≤ i by omega] using hp_adj)
            (by simpa [snoc2_apply_le, show p - 1 ≤ i by omega] using hpm_adj)
          have hflail2' : G.Adj (u p) r' ∨ G.Adj (u (p - 1)) r' := by
            simpa [snoc2_apply_le, show p ≤ i by omega, show p - 1 ≤ i by omega] using hflail2
          rcases hflail2' with hBp | hAp
          · exact CopFirstCaptures.of_step_to_robber cB
              (by simpa [cfg', hne_B0, hne_AB.symm] using SimpleGraph.IsStepOrStay.of_adj hBp)
          · exact CopFirstCaptures.of_step_to_robber cA
              (by simpa [cfg', hne_A0] using SimpleGraph.IsStepOrStay.of_adj hAp)

end ClaimsThreeFour

/-! ### 4. Step 2 Induction and Main Theorem 1.2 -/

section MainTheorem

private theorem step2_induction {V : Type*} {G : SimpleGraph V} {k m t : ℕ}
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph)
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (hm : 1 ≤ m) (h3m : k - 1 ≤ 3 * m) (ht : t ≤ 3 * m - 1)
    {w : ℕ → V} {lead : Step2Lead m}
    (hw : ∀ a < t, G.Adj (w a) (w (a + 1))) :
    ∀ (d i : ℕ), 1 ≤ i → i ≤ k - 3 → k - 3 - i = d →
      ∀ (u : ℕ → V) (r_prev r : V),
        u 0 = w (leadStartIdx t lead) →
        IsInducedPathSeq G (i + 3) (snoc2 u i r_prev r) →
        CopFirstCaptures G (step2Config w u t lead i) r := by
  intro d
  induction d with
  | zero =>
    intro i hi1 hi_le hdi u r_prev r _ hpath
    exfalso
    have hik : i + 3 = k := by omega
    have hpath_k : IsInducedPathSeq G k (fun a : Fin k ↦ snoc2 u i r_prev r ⟨a.1, by omega⟩) := by
      subst hik
      exact hpath
    exact not_isInducedPathSeq_of_free hPk hpath_k
  | succ d' ih =>
    intro i hi1 hi_le hdi u r_prev r hu0 hpath
    have hi_lt : i < k - 3 := by omega
    let u' : ℕ → V := Function.update u (i + 1) r_prev
    have hu'0 : u' 0 = w (leadStartIdx t lead) := by
      simpa [u', Function.update_of_ne (by omega : 0 ≠ i + 1)] using hu0
    have hcfg_eq : step2Config w u t lead i = step2Config w u' t lead i :=
      step2Config_congr fun a ha ↦ (Function.update_of_ne (by omega) r_prev u).symm
    have hu'_step : ∀ a ≤ i, G.IsStepOrStay (u' a) (u' (a + 1)) := by
      intro a ha
      have hadj := hpath.adj_succ (a := a) (by omega)
      refine SimpleGraph.IsStepOrStay.of_adj ?_
      dsimp only [u']
      rw [Function.update_of_ne (by omega)]
      by_cases ha_eq : a = i
      · subst ha_eq
        rw [Function.update_self]
        simpa [snoc2_apply_le, snoc2_penult] using hadj
      · rw [Function.update_of_ne (by omega)]
        simpa [snoc2_apply_le, show a ≤ i by omega, show a + 1 ≤ i by omega] using hadj
    have hleg : G.IsLegalCopStep (step2Config w u t lead i)
        (step2Config w u' t lead (i + 1)) := by
      rw [hcfg_eq]
      exact step2Config_legal ht hu'0 hw hu'_step
    have hrp_r : G.Adj r_prev r := by
      have h := hpath.adj_succ (a := i + 1) (by omega)
      have hlast : (⟨i + 2, by omega⟩ : Fin (i + 3)) = Fin.last (i + 2) := Fin.ext (by simp)
      simpa [snoc2_penult, hlast, snoc2_last] using h
    by_cases hi3 : 3 ≤ i
    · by_cases hv_ex : ∃ v : V, G.Adj r v ∧ v ≠ r_prev ∧ ¬ G.Adj r_prev v ∧
          ∃ ℓ ≤ i, G.Adj (u ℓ) v
      · obtain ⟨v, hvr, hv_ne, hv_nadj, hv_u⟩ := hv_ex
        exact claim_4_capture_of_neighbor hclaw hbfly hC4 hC5 hm ht hi3 (by omega) hu0
          hpath hvr hv_ne hv_nadj hv_u
      · push Not at hv_ex
        refine CopFirstCaptures.of_step hleg fun r' hrr' ↦ ?_
        by_cases hcap0 : G.IsStepOrStay r_prev r'
        · refine CopFirstCaptures.of_step_to_robber (leadCop hm lead) ?_
          rw [step2Config_leadCop hm]
          simpa [u'] using hcap0
        · rw [SimpleGraph.isStepOrStay_iff] at hcap0 hrr'
          push Not at hcap0
          rcases hrr' with rfl | hrr'_adj
          · exact (hcap0.2 hrp_r).elim
          · have hr'_u : ∀ a ≤ i, ¬ G.Adj (u a) r' := hv_ex r' hrr'_adj hcap0.1.symm hcap0.2
            exact ih (i + 1) (by omega) (by omega) (by omega) u' r r' hu'0
              (isInducedPathSeq_snoc2_succ hpath hrr'_adj hcap0.1.symm hcap0.2 hr'_u)
    · refine CopFirstCaptures.of_step hleg fun r' hrr' ↦ ?_
      by_cases hcap0 : G.IsStepOrStay r_prev r'
      · refine CopFirstCaptures.of_step_to_robber (leadCop hm lead) ?_
        rw [step2Config_leadCop hm]
        simpa [u'] using hcap0
      · by_cases hcap_u0 : i = 2 ∧ G.IsStepOrStay (u 0) r'
        · obtain ⟨hi2, hstep0⟩ := hcap_u0
          obtain ⟨cu, hcu, -⟩ := claim_1_cop_on_u0 ht (i := i + 1) (by omega) hu'0
          refine CopFirstCaptures.of_step_to_robber cu ?_
          rw [hcu]
          simpa [u', Function.update_of_ne (by omega : 0 ≠ i + 1)] using hstep0
        · rw [SimpleGraph.isStepOrStay_iff] at hcap0 hrr'
          push Not at hcap0
          rcases hrr' with rfl | hrr'_adj
          · exact (hcap0.2 hrp_r).elim
          · obtain ⟨hna_ui, hna_uim⟩ :=
              claim_3_no_adj_last_two hC4 hC5 hi1 hpath hrr'_adj hcap0.1.symm hcap0.2
            have hr'_u : ∀ a ≤ i, ¬ G.Adj (u a) r' := by
              intro a ha
              have hi12 : i = 1 ∨ i = 2 := by omega
              rcases hi12 with rfl | rfl
              · have ha01 : a = 0 ∨ a = 1 := by omega
                rcases ha01 with rfl | rfl
                · exact hna_uim
                · exact hna_ui
              · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
                rcases ha012 with rfl | rfl | rfl
                · intro hadj
                  exact hcap_u0 ⟨rfl, SimpleGraph.IsStepOrStay.of_adj hadj⟩
                · exact hna_uim
                · exact hna_ui
            exact ih (i + 1) (by omega) (by omega) (by omega) u' r r' hu'0
              (isInducedPathSeq_snoc2_succ hpath hrr'_adj hcap0.1.symm hcap0.2 hr'_u)

private theorem isInducedPathSeq_base_four {V : Type*} {G : SimpleGraph V}
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    {u : ℕ → V} {r₀ r₁ : V}
    (hu01 : G.Adj (u 0) (u 1)) (hu1r0 : G.Adj (u 1) r₀) (hr01 : G.Adj r₀ r₁)
    (hne0r0 : u 0 ≠ r₀) (hna0r0 : ¬ G.Adj (u 0) r₀)
    (hne1r1 : u 1 ≠ r₁) (hna1r1 : ¬ G.Adj (u 1) r₁) :
    IsInducedPathSeq G 4 (snoc2 u 1 r₀ r₁) := by
  have hna0r1 : ¬ G.Adj (u 0) r₁ := fun h01 ↦
    not_isInducedSubgraphFree_cycleGraph_four
      hu01 hu1r0 hr01 h01.symm hna0r0 hna1r1 hne0r0 hne1r1 hC4
  have hne0r1 : u 0 ≠ r₁ := fun h ↦ hna0r0 (h ▸ hr01.symm)
  have hp1 : IsInducedPathSeq G 2 ![u 0, u 1] := by
    rw [isInducedPathSeq_iff]
    refine ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · have ha : a.1 = 0 ∨ a.1 = 1 := by omega
      have hb : b.1 = 0 ∨ b.1 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Fin.ext (ha.trans hb.symm)
      · have : a = 0 := Fin.ext ha; have : b = 1 := Fin.ext hb; subst_vars
        exact (hu01.ne hab).elim
      · have : a = 1 := Fin.ext ha; have : b = 0 := Fin.ext hb; subst_vars
        exact (hu01.ne hab.symm).elim
      · exact Fin.ext (ha.trans hb.symm)
    · rw [SimpleGraph.pathGraph_adj]
      have ha : a.1 = 0 ∨ a.1 = 1 := by omega
      have hb : b.1 = 0 ∨ b.1 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have : a = 0 := Fin.ext ha; have : b = 0 := Fin.ext hb; subst_vars; simp
      · have : a = 0 := Fin.ext ha; have : b = 1 := Fin.ext hb; subst_vars; simp [hu01]
      · have : a = 1 := Fin.ext ha; have : b = 0 := Fin.ext hb; subst_vars; simp [hu01.symm]
      · have : a = 1 := Fin.ext ha; have : b = 1 := Fin.ext hb; subst_vars; simp
  have hp2 : IsInducedPathSeq G 3 (Fin.snoc ![u 0, u 1] r₀) := by
    refine hp1.snoc (by simpa using hu1r0) fun j ↦ ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simpa using ⟨hne0r0.symm, hna0r0⟩
  have hp3 : IsInducedPathSeq G 4 (Fin.snoc (Fin.snoc ![u 0, u 1] r₀) r₁) := by
    refine hp2.snoc (by simpa using hr01) fun j ↦ ?_
    have hj : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hj with hj | hj
    · have : j = 0 := Fin.ext hj; subst this
      simpa using ⟨hne0r1.symm, hna0r1⟩
    · have : j = 1 := Fin.ext hj; subst this
      simpa using ⟨hne1r1.symm, hna1r1⟩
  have heq : Fin.snoc (Fin.snoc ![u 0, u 1] r₀) r₁ = snoc2 u 1 r₀ r₁ := by
    funext a
    have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
    rcases ha with h | h | h | h
    · have : a = 0 := Fin.ext h; subst this; simp
    · have : a = 1 := Fin.ext h; subst this; simp
    · have : a = 2 := Fin.ext h; subst this; simp [snoc2_def]
    · have : a = 3 := Fin.ext h; subst this; simp [snoc2_def]
  exact heq ▸ hp3

private theorem step1_domination {m t q : ℕ} (ht : t ≤ 3 * m - 1) (hq : q ≤ t) :
    ∃ c : StrategyCop m,
      step1StartIdx t c = q ∨ step1StartIdx t c + 1 = q ∨ q + 1 = step1StartIdx t c := by
  by_cases hq2 : q ≤ 1
  · exact ⟨.ddown, by simp; omega⟩
  · let j : Fin m := ⟨(t - q + 1) / 3, by omega⟩
    refine ⟨.path j, ?_⟩
    simp only [step1StartIdx_path, j]
    omega

private theorem step2_capture_of_step1 {V : Type*} {G : SimpleGraph V} {k m t : ℕ}
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph)
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (hk4 : 4 ≤ k) (hm : 1 ≤ m) (h3m : k - 1 ≤ 3 * m) (ht_le : t ≤ k - 2)
    {w : ℕ → V} {r : V}
    (hw_path : IsInducedPathSeq G (t + 1) (fun a : Fin (t + 1) ↦ w a.1))
    (hq : ∃ q ≤ t, G.IsStepOrStay (w q) r) :
    CopFirstCaptures G (step1Config w 3 m t) r := by
  have ht : t ≤ 3 * m - 1 := by omega
  by_cases hcap : ∃ c : StrategyCop m, G.IsStepOrStay (step1Config w 3 m t c) r
  · obtain ⟨c, hc⟩ := hcap
    exact CopFirstCaptures.of_step_to_robber c hc
  · push Not at hcap
    obtain ⟨q, hq_le, hq_step⟩ := hq
    obtain ⟨c, hc_dom⟩ := step1_domination ht hq_le
    have hidx_ne : step1StartIdx t c ≠ q := fun heq ↦
      hcap c (by rwa [step1Config_eq_startIdx, heq])
    have hadj_c_q : G.Adj (w (step1StartIdx t c)) (w q) := by
      have hiff := hw_path.adj_iff ⟨step1StartIdx t c, by have := step1StartIdx_le t c; omega⟩
        ⟨q, by omega⟩
      exact hiff.mpr (by dsimp; omega)
    have hqr : G.Adj (w q) r := by
      rw [SimpleGraph.isStepOrStay_iff] at hq_step
      rcases hq_step with rfl | hadj
      · exact (hcap c (by rw [step1Config_eq_startIdx]; exact
          SimpleGraph.IsStepOrStay.of_adj hadj_c_q)).elim
      · exact hadj
    have hlead_ex : ∃ (lead : Step2Lead m) (u₁ : V),
        G.Adj (w (leadStartIdx t lead)) u₁ ∧ G.Adj u₁ r := by
      by_cases h0 : ∃ x : V, G.Adj (w 0) x ∧ G.Adj x r
      · obtain ⟨x, hx1, hx2⟩ := h0
        exact ⟨.ddown, x, by simpa using hx1, hx2⟩
      · by_cases ht' : ∃ x : V, G.Adj (w t) x ∧ G.Adj x r
        · obtain ⟨x, hx1, hx2⟩ := ht'
          exact ⟨.top, x, by simpa using hx1, hx2⟩
        · cases c with
          | up => exact (ht' ⟨w q, by simpa using hadj_c_q, hqr⟩).elim
          | down | ddown => exact (h0 ⟨w q, by simpa using hadj_c_q, hqr⟩).elim
          | path ℓ =>
            by_cases hℓ0 : ℓ.1 = 0
            · refine (ht' ⟨w q, ?_, hqr⟩).elim
              simpa [hℓ0] using hadj_c_q
            · exact ⟨.mid ℓ (by omega), w q, by simpa using hadj_c_q, hqr⟩
    obtain ⟨lead, u₁, hu01, hu1r⟩ := hlead_ex
    let u : ℕ → V := fun n ↦ if n = 0 then w (leadStartIdx t lead) else u₁
    have hu0 : u 0 = w (leadStartIdx t lead) := by simp [u]
    have hhw : ∀ a < t, G.Adj (w a) (w (a + 1)) := fun a ha ↦ hw_path.adj_succ (a := a) (by omega)
    have hcfg0 : step1Config w 3 m t = step2Config w u t lead 0 := (step2Config_zero ht hu0).symm
    have hleg1 : G.IsLegalCopStep (step2Config w u t lead 0) (step2Config w u t lead 1) := by
      refine step2Config_legal ht hu0 hhw fun a ha ↦ ?_
      have ha0 : a = 0 := by omega
      subst ha0
      simpa [u] using SimpleGraph.IsStepOrStay.of_adj hu01
    rw [hcfg0]
    refine CopFirstCaptures.of_step hleg1 fun r₁ hr₁ ↦ ?_
    by_cases hcap1 : G.IsStepOrStay u₁ r₁
    · refine CopFirstCaptures.of_step_to_robber (leadCop hm lead) ?_
      rw [step2Config_leadCop hm]
      simpa [u] using hcap1
    · have hno0 : ¬ G.IsStepOrStay (u 0) r := by
        have h := hcap (leadCop hm lead)
        rwa [step1Config_eq_startIdx, step1StartIdx_leadCop hm, ← hu0] at h
      rw [SimpleGraph.isStepOrStay_iff] at hcap1 hr₁ hno0
      push Not at hcap1 hno0
      rcases hr₁ with rfl | hrr1
      · exact (hcap1.2 hu1r).elim
      · have hbase : IsInducedPathSeq G 4 (snoc2 u 1 r r₁) :=
          isInducedPathSeq_base_four hC4 (by simpa [u] using hu01) (by simpa [u] using hu1r)
            hrr1 hno0.1 hno0.2 (by simpa [u] using hcap1.1) (by simpa [u] using hcap1.2)
        exact step2_induction hPk hclaw hbfly hC4 hC5 hm h3m ht hhw
          (k - 3 - 1) 1 (le_refl 1) (by omega) rfl u r r₁ hu0 hbase

/-- **Theorem 1.2** (`\label{Thm: path,claw,butterfly free}`): every connected
`(P_k, claw, butterfly, C_4, C_5)`-free graph `G` has cop number at most
`⌈(k - 1) / 3⌉ + 3`. -/
theorem theorem_1_2_path_claw_butterfly_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected)
    (hPk : G.IsInducedSubgraphFree (pathGraph k))
    (hclaw : G.IsInducedSubgraphFree clawGraph)
    (hbfly : G.IsInducedSubgraphFree butterflyGraph)
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4))
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.copNumber ≤ (⌈((k : ℚ) - 1) / 3⌉₊ + 3 : ℕ) := by
  by_cases hk3 : k ≤ 3
  · exact (copNumber_le_one_of_pathGraph_three_free hconn hPk hk3).trans
      (by exact_mod_cast (by omega : 1 ≤ ⌈((k : ℚ) - 1) / 3⌉₊ + 3))
  · have hk4 : 4 ≤ k := by omega
    rw [ceil_sub_one_div_three k (by omega)]
    set m : ℕ := (k + 1) / 3
    have hm : 1 ≤ m := by omega
    have h3m : k - 1 ≤ 3 * m := by omega
    obtain ⟨w₀⟩ := hconn.nonempty
    refine copNumber_le_of_copFirst_equiv (finEquivStrategyCop m)
      (step1Config (fun _ ↦ w₀) 3 m 0) ?_
    exact gyarfas_step1_capture hconn hPk (by omega) w₀ fun t w r ht_le hw_path hq ↦
      step2_capture_of_step1 hPk hclaw hbfly hC4 hC5 hk4 hm h3m ht_le hw_path hq

end MainTheorem

end Papers.arxiv_2509_10941
