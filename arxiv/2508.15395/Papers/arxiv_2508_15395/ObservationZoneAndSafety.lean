module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Observation Zone, Speed Regulation, Exit Time, and Pair Safety

Formalization of the corridor observation-zone ordering, virtual lead/trail agent extension,
entry speed-regulation invariant, terminal exit time, pair-length monotonicity trichotomy,
and safety principle from Liu, Pan, Tan, Zhong, and Chen (`arXiv:2508.15395v1`), proved under
standard Lean axioms.

## Main declarations

- **Observation zone & virtual agents**: `inObservationZone`, `obsZoneList`, `obsZoneList_mem`,
  `obsZoneList_pairwise`, `obsZoneList_nodup`, `virtualLeadAgent`,
  `virtualLeadAgent_x_eq_integral`, `virtualTrailAgent`, `virtualTrailAgent_x_eq_integral`,
  `extendedObsList`, `extendedObsList_pairwise`, `extendedObsList_mem_inObservationZone`,
  `extendedObsList_nodup`, `extendedObsList_virtual_gap`.
- **Entry speed regulation**: `regulatedSpeed`, `regulatedSpeed_pos`,
  `regulatedSpeed_preserves_separation`.
- **Exit time & pair safety**: `exitTime`, `exitTime_const`, `x_exitTime`, `reachTime`,
  `reachTime_const`, `x_reachTime`, `exitTime_eq_reachTime_add`, `pairLength`,
  `pairLength_strictMono`, `pairLength_strictAnti`, `pairLength_const`, `pairLength_mono`,
  `pairLength_anti`, `IsSafePair`, `isSafePair_at_exitTime`, `isSafePair_of_le_of_init`,
  `PassesTerminalSafety`, `isSafePair_of_passesTerminalSafety`, `pairLength_ge_Icc_iff`,
  `erratum_case1_terminal_safety_insufficient`.
-/

public section

namespace Papers.arxiv_2508_15395

/-! ### 1. Observation zone, virtual agents, and speed regulation -/

section ObservationZoneAndSpeed

/-- Membership predicate for the observation zone `H(t)` upstream of the vertiport:
`-L_o ≤ a.x t ≤ 0` and `a.z t = G.corridorTopZ`. -/
@[expose] def inObservationZone (G : CorridorGeometry) (t : ℝ) (a : CorridorAircraft) : Prop :=
  -G.L_o ≤ a.x t ∧ a.x t ≤ 0 ∧ a.z t = G.corridorTopZ

/-- Definitional expansion of `inObservationZone`. -/
theorem inObservationZone_def (G : CorridorGeometry) (t : ℝ) (a : CorridorAircraft) :
    inObservationZone G t a ↔ -G.L_o ≤ a.x t ∧ a.x t ≤ 0 ∧ a.z t = G.corridorTopZ := Iff.rfl

/-- Characterization of `inObservationZone`. -/
theorem inObservationZone_iff (G : CorridorGeometry) (t : ℝ) (a : CorridorAircraft) :
    inObservationZone G t a ↔ -G.L_o ≤ a.x t ∧ a.x t ≤ 0 ∧ a.z t = G.corridorTopZ := Iff.rfl

/-- Ordered list `H(t)` of corridor aircraft in the observation zone at time `t`, filtered from `K`
and sorted in ascending order of distance from the vertiport (descending `a.x t`). -/
@[expose] noncomputable def obsZoneList (G : CorridorGeometry) (K : List CorridorAircraft)
    (t : ℝ) : List CorridorAircraft :=
  (K.filter (fun a ↦ @decide (inObservationZone G t a) (Classical.propDecidable _))).mergeSort
    (fun a b ↦ @decide (b.x t ≤ a.x t) (Classical.propDecidable _))

/-- Definitional expansion of `obsZoneList`. -/
theorem obsZoneList_def (G : CorridorGeometry) (K : List CorridorAircraft) (t : ℝ) :
    obsZoneList G K t =
      (K.filter (fun a ↦ @decide (inObservationZone G t a) (Classical.propDecidable _))).mergeSort
        (fun a b ↦ @decide (b.x t ≤ a.x t) (Classical.propDecidable _)) := rfl

/-- Membership in `obsZoneList G K t` characterizes aircraft in `K` inside the observation
zone at time `t`. -/
theorem obsZoneList_mem (G : CorridorGeometry) (K : List CorridorAircraft) (t : ℝ)
    (a : CorridorAircraft) :
    a ∈ obsZoneList G K t ↔ a ∈ K ∧ inObservationZone G t a := by
  classical
  let p := fun x : CorridorAircraft ↦ @decide (inObservationZone G t x) (Classical.propDecidable _)
  let le := fun x y : CorridorAircraft ↦ @decide (y.x t ≤ x.x t) (Classical.propDecidable _)
  have hperm := List.mergeSort_perm (K.filter p) le
  rw [obsZoneList_def]
  change a ∈ (K.filter p).mergeSort le ↔ a ∈ K ∧ inObservationZone G t a
  rw [hperm.mem_iff, List.mem_filter]; simp [p]

/-- Every `obsZoneList G K t` is ordered in descending longitudinal position `a.x t` (ascending
distance `-a.x t` from the vertiport). -/
theorem obsZoneList_pairwise (G : CorridorGeometry) (K : List CorridorAircraft) (t : ℝ) :
    (obsZoneList G K t).Pairwise (fun a b ↦ b.x t ≤ a.x t) := by
  classical
  let p := fun x : CorridorAircraft ↦ @decide (inObservationZone G t x) (Classical.propDecidable _)
  let le := fun x y : CorridorAircraft ↦ @decide (y.x t ≤ x.x t) (Classical.propDecidable _)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab
  have htotal : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [Bool.or_eq_true, le, decide_eq_true_eq]; exact le_total (b.x t) (a.x t)
  have hsorted : ((K.filter p).mergeSort le).Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort htrans htotal (K.filter p)
  rw [obsZoneList_def]
  change ((K.filter p).mergeSort le).Pairwise (fun a b ↦ b.x t ≤ a.x t)
  exact hsorted.imp (by intro a b hab; simpa [le, decide_eq_true_eq] using hab)

/-- `obsZoneList G K t` has no duplicates whenever `K` has no duplicates. -/
theorem obsZoneList_nodup (G : CorridorGeometry) {K : List CorridorAircraft} (hK : K.Nodup)
    (t : ℝ) :
    (obsZoneList G K t).Nodup := by
  classical
  let p := fun x : CorridorAircraft ↦ @decide (inObservationZone G t x) (Classical.propDecidable _)
  let le := fun x y : CorridorAircraft ↦ @decide (y.x t ≤ x.x t) (Classical.propDecidable _)
  rw [obsZoneList_def]
  exact ((List.mergeSort_perm (K.filter p) le).nodup_iff).mpr (hK.filter p)

/-- Virtual lead agent `I^+` placed at the vertiport origin `x = 0` at request time `t_q` with
minimum corridor cruise speed `v_c_min`. -/
@[expose] noncomputable def virtualLeadAgent (G : CorridorGeometry) (v_c_min t_q : ℝ) :
    CorridorAircraft :=
  ⟨0, G.corridorTopZ, v_c_min, 0, t_q⟩

/-- Definitional expansion of `virtualLeadAgent`. -/
theorem virtualLeadAgent_def (G : CorridorGeometry) (v_c_min t_q : ℝ) :
    virtualLeadAgent G v_c_min t_q = ⟨0, G.corridorTopZ, v_c_min, 0, t_q⟩ := rfl

/-- Integral kinematics `(virtualLeadAgent G v_c_min t_q).x t = ∫ τ in t_q..t, v_c_min`. -/
theorem virtualLeadAgent_x_eq_integral (G : CorridorGeometry) (v_c_min t_q t : ℝ) :
    (virtualLeadAgent G v_c_min t_q).x t = ∫ _τ in t_q..t, v_c_min := by
  rw [virtualLeadAgent_def, CorridorAircraft.x_def, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Virtual lead agent altitude remains `G.corridorTopZ` for all `t`. -/
theorem virtualLeadAgent_z_eq (G : CorridorGeometry) (v_c_min t_q t : ℝ) :
    (virtualLeadAgent G v_c_min t_q).z t = G.corridorTopZ := by
  rw [virtualLeadAgent_def, CorridorAircraft.z_def]; simp

/-- Virtual trail agent `I^-` placed at the upstream boundary `-L_o` at request time `t_q` with
velocity matching `h_last`. -/
@[expose] noncomputable def virtualTrailAgent (G : CorridorGeometry) (h_last : CorridorAircraft)
    (t_q : ℝ) : CorridorAircraft :=
  ⟨-G.L_o, G.corridorTopZ, h_last.vx, h_last.vz, t_q⟩

/-- Definitional expansion of `virtualTrailAgent`. -/
theorem virtualTrailAgent_def (G : CorridorGeometry) (h_last : CorridorAircraft) (t_q : ℝ) :
    virtualTrailAgent G h_last t_q = ⟨-G.L_o, G.corridorTopZ, h_last.vx, h_last.vz, t_q⟩ := rfl

/-- Integral kinematics `(virtualTrailAgent G h_last t_q).x t = -G.L_o + ∫ τ in t_q..t, h_last.vx`.
-/
theorem virtualTrailAgent_x_eq_integral (G : CorridorGeometry) (h_last : CorridorAircraft)
    (t_q t : ℝ) :
    (virtualTrailAgent G h_last t_q).x t = -G.L_o + ∫ _τ in t_q..t, h_last.vx := by
  rw [virtualTrailAgent_def, CorridorAircraft.x_def, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Four-case extended observation list `H_e(t_q)` augmenting a non-empty `H` with `I^+` when
`h₁.x t_q ≤ -2 * G.L_s` and with `I^-` when `-G.L_o + 2 * G.L_s ≤ h_last.x t_q`. -/
@[expose] noncomputable def extendedObsList (G : CorridorGeometry) (v_c_min t_q : ℝ)
    (H : List CorridorAircraft) : List CorridorAircraft :=
  match H with
  | [] => []
  | h₁ :: rest =>
      let h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
      let iPlus := virtualLeadAgent G v_c_min t_q
      let iMinus := virtualTrailAgent G h_last t_q
      let _ := Classical.propDecidable
      if h₁.x t_q ≤ -2 * G.L_s then
        if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then iPlus :: ((h₁ :: rest) ++ [iMinus])
        else iPlus :: (h₁ :: rest)
      else
        if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then (h₁ :: rest) ++ [iMinus]
        else h₁ :: rest

/-- Definitional characterization of `extendedObsList`. -/
theorem extendedObsList_def (G : CorridorGeometry) (v_c_min t_q : ℝ)
    (H : List CorridorAircraft) :
    extendedObsList G v_c_min t_q H =
      match H with
      | [] => []
      | h₁ :: rest =>
          let h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
          let iPlus := virtualLeadAgent G v_c_min t_q
          let iMinus := virtualTrailAgent G h_last t_q
          let _ := Classical.propDecidable
          if h₁.x t_q ≤ -2 * G.L_s then
            if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then iPlus :: ((h₁ :: rest) ++ [iMinus])
            else iPlus :: (h₁ :: rest)
          else
            if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then (h₁ :: rest) ++ [iMinus]
            else h₁ :: rest := by
  cases H <;> rfl

/-- Empty-list simplification for `extendedObsList`. -/
@[simp, grind =]
theorem extendedObsList_nil (G : CorridorGeometry) (v_c_min t_q : ℝ) :
    extendedObsList G v_c_min t_q [] = [] := rfl

/-- Non-empty list expansion for `extendedObsList`. -/
theorem extendedObsList_cons (G : CorridorGeometry) (v_c_min t_q : ℝ)
    (h₁ : CorridorAircraft) (rest : List CorridorAircraft) :
    extendedObsList G v_c_min t_q (h₁ :: rest) =
      let h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
      let iPlus := virtualLeadAgent G v_c_min t_q
      let iMinus := virtualTrailAgent G h_last t_q
      let _ := Classical.propDecidable
      if h₁.x t_q ≤ -2 * G.L_s then
        if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then iPlus :: ((h₁ :: rest) ++ [iMinus])
        else iPlus :: (h₁ :: rest)
      else
        if -G.L_o + 2 * G.L_s ≤ h_last.x t_q then (h₁ :: rest) ++ [iMinus]
        else h₁ :: rest := rfl

private lemma pairwise_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {x : α}
    (hl : l.Pairwise R) (hx : ∀ a ∈ l, R a x) : (l ++ [x]).Pairwise R :=
  List.pairwise_append.mpr ⟨hl, List.pairwise_singleton R x, fun a ha b hb ↦ by
    simp only [List.mem_singleton] at hb; subst hb; exact hx a ha⟩

/-- The four-case extended observation list preserves descending longitudinal order whenever `H`
is ordered and all elements of `H` lie in the observation zone at time `t_q`. -/
theorem extendedObsList_pairwise (G : CorridorGeometry) (v_c_min t_q : ℝ)
    {H : List CorridorAircraft}
    (hpw : H.Pairwise (fun a b ↦ b.x t_q ≤ a.x t_q))
    (hobs : ∀ h ∈ H, inObservationZone G t_q h) :
    (extendedObsList G v_c_min t_q H).Pairwise (fun a b ↦ b.x t_q ≤ a.x t_q) := by
  classical
  cases H with
  | nil => simp [extendedObsList]
  | cons h₁ rest =>
    set h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
    set iPlus := virtualLeadAgent G v_c_min t_q
    set iMinus := virtualTrailAgent G h_last t_q
    have hiPlus_x : iPlus.x t_q = 0 := by
      simp [iPlus, virtualLeadAgent_def, CorridorAircraft.x_def]
    have hiMinus_x : iMinus.x t_q = -G.L_o := by
      simp [iMinus, virtualTrailAgent_def, CorridorAircraft.x_def]
    have hiPlus_le : ∀ b ∈ h₁ :: rest, b.x t_q ≤ iPlus.x t_q := fun b hb ↦ by
      rw [hiPlus_x]; exact (hobs b hb).2.1
    have hiMinus_le : ∀ a ∈ h₁ :: rest, iMinus.x t_q ≤ a.x t_q := fun a ha ↦ by
      rw [hiMinus_x]; exact (hobs a ha).1
    have hLo_nonneg : iMinus.x t_q ≤ iPlus.x t_q := by
      have h1 := hobs h₁ (by simp); rw [hiMinus_x, hiPlus_x]; exact le_trans h1.1 h1.2.1
    rw [extendedObsList_cons]; dsimp only
    split_ifs
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, pairwise_append_singleton hpw hiMinus_le⟩
      rcases List.mem_append.mp hb with hb' | hb'
      · exact hiPlus_le b hb'
      · simp only [List.mem_singleton] at hb'; subst hb'; exact hLo_nonneg
    · exact List.pairwise_cons.mpr ⟨hiPlus_le, hpw⟩
    · exact pairwise_append_singleton hpw hiMinus_le
    · exact hpw

/-- Every element of `extendedObsList G v_c_min t_q H` remains in the observation zone at `t_q`
when `H` consists of observation-zone aircraft. -/
theorem extendedObsList_mem_inObservationZone (G : CorridorGeometry) (v_c_min t_q : ℝ)
    {H : List CorridorAircraft} (hobs : ∀ h ∈ H, inObservationZone G t_q h) :
    ∀ h ∈ extendedObsList G v_c_min t_q H, inObservationZone G t_q h := by
  classical
  cases H with
  | nil => intro h hh; simp [extendedObsList] at hh
  | cons h₁ rest =>
    set h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
    set iPlus := virtualLeadAgent G v_c_min t_q
    set iMinus := virtualTrailAgent G h_last t_q
    have hLo : -G.L_o ≤ 0 := by have h1 := hobs h₁ (by simp); exact le_trans h1.1 h1.2.1
    have hiPlus_obs : inObservationZone G t_q iPlus := by
      rw [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def]
      simp only [iPlus, virtualLeadAgent_def, sub_self, mul_zero, add_zero]
      exact ⟨hLo, le_rfl, trivial⟩
    have hiMinus_obs : inObservationZone G t_q iMinus := by
      rw [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def]
      simp only [iMinus, virtualTrailAgent_def, sub_self, mul_zero, add_zero]
      exact ⟨le_rfl, hLo, trivial⟩
    rw [extendedObsList_cons]; dsimp only
    intro h hh
    split_ifs at hh
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact hiPlus_obs
      · rcases List.mem_append.mp hh' with hh'' | hh''
        · exact hobs h hh''
        · rw [List.mem_singleton] at hh''; subst hh''; exact hiMinus_obs
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact hiPlus_obs
      · exact hobs h hh'
    · rcases List.mem_append.mp hh with hh' | hh'
      · exact hobs h hh'
      · rw [List.mem_singleton] at hh'; subst hh'; exact hiMinus_obs
    · exact hobs h hh

private lemma getLast_x_le_of_pairwise {t_q : ℝ} :
    ∀ {l : List CorridorAircraft} (hl : l ≠ []),
      l.Pairwise (fun a b ↦ b.x t_q ≤ a.x t_q) →
      ∀ h ∈ l, (l.getLast hl).x t_q ≤ h.x t_q
  | [], hl, _, _, _ => absurd rfl hl
  | [x], _, _, h, hh => by
      simp only [List.getLast_singleton, List.mem_singleton] at hh ⊢; subst hh; exact le_rfl
  | x :: y :: rest, _, hpw, h, hh => by
      rw [List.getLast_cons (List.cons_ne_nil y rest)]
      obtain ⟨hx, hpw'⟩ := List.pairwise_cons.mp hpw
      have ih := getLast_x_le_of_pairwise (List.cons_ne_nil y rest) hpw'
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact hx _ (List.getLast_mem (List.cons_ne_nil y rest))
      · exact ih h hh'

/-- The four-case extended observation list has no duplicates whenever `H` has no duplicates and
is ordered in descending longitudinal position `a.x t_q` under positive `L_s` and `L_o`. -/
theorem extendedObsList_nodup (G : CorridorGeometry) (v_c_min t_q : ℝ)
    (hLs : 0 < G.L_s) (hLo : 0 < G.L_o) {H : List CorridorAircraft} (hnd : H.Nodup)
    (hpw : H.Pairwise (fun a b ↦ b.x t_q ≤ a.x t_q))
    (hobs : ∀ h ∈ H, inObservationZone G t_q h) :
    (extendedObsList G v_c_min t_q H).Nodup := by
  classical
  cases H with
  | nil => simp [extendedObsList]
  | cons h₁ rest =>
    set h_last := (h₁ :: rest).getLast (List.cons_ne_nil h₁ rest)
    set iPlus := virtualLeadAgent G v_c_min t_q
    set iMinus := virtualTrailAgent G h_last t_q
    have hiPlus_x : iPlus.x t_q = 0 := by
      simp [iPlus, virtualLeadAgent_def, CorridorAircraft.x_def]
    have hiMinus_x : iMinus.x t_q = -G.L_o := by
      simp [iMinus, virtualTrailAgent_def, CorridorAircraft.x_def]
    have h_le_h1 : ∀ h ∈ h₁ :: rest, h.x t_q ≤ h₁.x t_q := by
      obtain ⟨h1_rest, _⟩ := List.pairwise_cons.mp hpw
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact le_rfl
      · exact h1_rest h hh'
    have hlast_le : ∀ h ∈ h₁ :: rest, h_last.x t_q ≤ h.x t_q :=
      getLast_x_le_of_pairwise (List.cons_ne_nil h₁ rest) hpw
    have hiPlus_ne : iPlus ≠ iMinus := by
      intro heq
      have hx : iPlus.x t_q = iMinus.x t_q := congrArg (fun a ↦ a.x t_q) heq
      linarith
    have hiPlus_not_mem : h₁.x t_q ≤ -2 * G.L_s → iPlus ∉ h₁ :: rest := by
      intro h1_cond hmem
      have hle := h_le_h1 iPlus hmem
      linarith
    have hiMinus_not_mem : -G.L_o + 2 * G.L_s ≤ h_last.x t_q → iMinus ∉ h₁ :: rest := by
      intro hlast_cond hmem
      have hle := hlast_le iMinus hmem
      linarith
    have hnd_append : -G.L_o + 2 * G.L_s ≤ h_last.x t_q →
        ((h₁ :: rest) ++ [iMinus]).Nodup := by
      intro hlast_cond
      refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton iMinus, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact fun heq ↦ hiMinus_not_mem hlast_cond (heq ▸ ha)
    rw [extendedObsList_cons]; dsimp only
    split_ifs with h1_cond hlast_cond hlast_cond'
    · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd_append hlast_cond⟩
      rcases List.mem_append.mp hmem with hmem' | hmem'
      · exact hiPlus_not_mem h1_cond hmem'
      · simp only [List.mem_singleton] at hmem'; exact hiPlus_ne hmem'
    · exact List.nodup_cons.mpr ⟨hiPlus_not_mem h1_cond, hnd⟩
    · exact hnd_append hlast_cond'
    · exact hnd

/-- Single-adjustment entry speed regulation rule upon entering the observation zone at `x = -L_o`
behind a preceding aircraft at `x_prev_at_entry` cruising at speed `v_prev`. -/
@[expose] noncomputable def regulatedSpeed (G : CorridorGeometry)
    (v_entry v_prev x_prev_at_entry : ℝ) : ℝ :=
  min v_entry (v_prev * (G.L_m + G.L_o - G.L_s) / (G.L_m - x_prev_at_entry))

/-- Definitional expansion of `regulatedSpeed`. -/
theorem regulatedSpeed_def (G : CorridorGeometry) (v_entry v_prev x_prev_at_entry : ℝ) :
    regulatedSpeed G v_entry v_prev x_prev_at_entry =
      min v_entry (v_prev * (G.L_m + G.L_o - G.L_s) / (G.L_m - x_prev_at_entry)) := rfl

/-- Under positive entry speed, positive leader speed, initial separation at least `L_s`, and
`x_prev_at_entry < G.L_m`, `regulatedSpeed` produces a strictly positive cruise speed. -/
theorem regulatedSpeed_pos {G : CorridorGeometry} {v_entry v_prev x_prev_at_entry : ℝ}
    (hv_entry : 0 < v_entry) (hv_prev : 0 < v_prev)
    (hx_lt : x_prev_at_entry < G.L_m) (hsep0 : -G.L_o + G.L_s ≤ x_prev_at_entry) :
    0 < regulatedSpeed G v_entry v_prev x_prev_at_entry := by
  rw [regulatedSpeed_def, lt_min_iff]
  refine ⟨hv_entry, div_pos (mul_pos hv_prev ?_) (sub_pos.mpr hx_lt)⟩
  linarith

/-- `regulatedSpeed` never exceeds the requested entry speed `v_entry`. -/
theorem regulatedSpeed_le_entry (G : CorridorGeometry) (v_entry v_prev x_prev_at_entry : ℝ) :
    regulatedSpeed G v_entry v_prev x_prev_at_entry ≤ v_entry :=
  min_le_left _ _

/-- **Speed-regulation separation invariant**: adjusting the following eVTOL's longitudinal speed
to `regulatedSpeed G v_entry v_prev x_prev_at_entry` upon entry at `-G.L_o` preserves longitudinal
separation `≥ G.L_s` throughout `[t_e, t_exit]` until the preceding eVTOL exits at `G.L_m`. -/
theorem regulatedSpeed_preserves_separation
    {G : CorridorGeometry} {v_entry v_prev x_prev_at_entry t_e : ℝ}
    (hv_prev : 0 < v_prev) (hx_lt : x_prev_at_entry < G.L_m)
    (hsep0 : -G.L_o + G.L_s ≤ x_prev_at_entry) :
    let v_curr := regulatedSpeed G v_entry v_prev x_prev_at_entry
    let x_prev := fun t ↦ x_prev_at_entry + v_prev * (t - t_e)
    let x_curr := fun t ↦ -G.L_o + v_curr * (t - t_e)
    let t_exit := t_e + (G.L_m - x_prev_at_entry) / v_prev
    ∀ t ∈ Set.Icc t_e t_exit, G.L_s ≤ x_prev t - x_curr t := by
  intro v_curr x_prev x_curr t_exit t ht
  have hden : G.L_m - x_prev_at_entry ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
  have hv_le : v_curr ≤ v_prev * (G.L_m + G.L_o - G.L_s) / (G.L_m - x_prev_at_entry) :=
    min_le_right _ _
  have hdt_exit : t_exit - t_e = (G.L_m - x_prev_at_entry) / v_prev := by dsimp [t_exit]; ring
  have hdt_pos : 0 ≤ t_exit - t_e := by
    rw [hdt_exit]; exact div_nonneg (sub_nonneg.mpr hx_lt.le) hv_prev.le
  have hexit_curr : v_curr * (t_exit - t_e) ≤ G.L_m + G.L_o - G.L_s := by
    calc
      v_curr * (t_exit - t_e)
          ≤ (v_prev * (G.L_m + G.L_o - G.L_s) / (G.L_m - x_prev_at_entry)) *
              ((G.L_m - x_prev_at_entry) / v_prev) := by
            rw [hdt_exit]
            exact mul_le_mul_of_nonneg_right hv_le (div_nonneg (sub_nonneg.mpr hx_lt.le) hv_prev.le)
      _ = G.L_m + G.L_o - G.L_s := by field_simp [hv_prev.ne', hden]
  have hexit_sep : G.L_s ≤ x_prev t_exit - x_curr t_exit := by
    have hp : x_prev t_exit = G.L_m := by
      dsimp [x_prev]; rw [hdt_exit]; field_simp [hv_prev.ne']; ring
    have hc : x_curr t_exit ≤ G.L_m - G.L_s := by dsimp [x_curr]; linarith
    linarith
  have h0_sep : G.L_s ≤ x_prev_at_entry + G.L_o := by linarith
  have hdiff : x_prev t - x_curr t = (x_prev_at_entry + G.L_o) + (v_prev - v_curr) * (t - t_e) := by
    dsimp [x_prev, x_curr]; ring
  have hdiff_exit : x_prev t_exit - x_curr t_exit =
      (x_prev_at_entry + G.L_o) + (v_prev - v_curr) * (t_exit - t_e) := by
    dsimp [x_prev, x_curr]; ring
  rw [hdiff]
  by_cases hvc : v_curr ≤ v_prev
  · linarith [mul_nonneg (sub_nonneg.mpr hvc) (sub_nonneg.mpr ht.1)]
  · have hvle : v_prev - v_curr ≤ 0 := sub_nonpos.mpr (le_of_not_ge hvc)
    linarith [mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2 t_e) hvle]

end ObservationZoneAndSpeed

/-! ### 2. Terminal exit time, pair length trichotomy, and safety principle -/

section ExitTimeAndPairSafety

/-- Predicted time `T_k^{ter}` at which corridor aircraft `a` reaches the TM-section endpoint
`x' = G.L_m`, evaluated from its state at time `t`. -/
@[expose] noncomputable def exitTime (G : CorridorGeometry) (a : CorridorAircraft) (t : ℝ) : ℝ :=
  (G.L_m - a.x t) / a.vx + t

/-- Definitional expansion of `exitTime`. -/
theorem exitTime_def (G : CorridorGeometry) (a : CorridorAircraft) (t : ℝ) :
    exitTime G a t = (G.L_m - a.x t) / a.vx + t := rfl

/-- For nonzero cruise speed `a.vx ≠ 0`, `exitTime G a t` is independent of `t`. -/
theorem exitTime_eq (G : CorridorGeometry) {a : CorridorAircraft} (hvx : a.vx ≠ 0) (t₁ t₂ : ℝ) :
    exitTime G a t₁ = exitTime G a t₂ := by
  simp only [exitTime_def, CorridorAircraft.x_def]; field_simp [hvx]; ring

/-- Specializing `exitTime_eq` to the aircraft's reference time `a.t0`. -/
theorem exitTime_const (G : CorridorGeometry) {a : CorridorAircraft} (hvx : a.vx ≠ 0) (t : ℝ) :
    exitTime G a t = exitTime G a a.t0 :=
  exitTime_eq G hvx t a.t0

/-- Evaluating `a.x` at `exitTime G a t` gives `G.L_m` whenever `a.vx ≠ 0`. -/
theorem x_exitTime (G : CorridorGeometry) {a : CorridorAircraft} (hvx : a.vx ≠ 0) (t : ℝ) :
    a.x (exitTime G a t) = G.L_m := by
  rw [exitTime_const G hvx t, CorridorAircraft.x_def, exitTime_def, CorridorAircraft.x_t0]
  field_simp [hvx]; ring

/-- Predicted time `T_k^f` at which corridor aircraft `a` reaches longitudinal position `x_f`,
evaluated from its state at time `t`. -/
@[expose] noncomputable def reachTime (a : CorridorAircraft) (x_f t : ℝ) : ℝ :=
  (x_f - a.x t) / a.vx + t

/-- Definitional expansion of `reachTime`. -/
theorem reachTime_def (a : CorridorAircraft) (x_f t : ℝ) :
    reachTime a x_f t = (x_f - a.x t) / a.vx + t := rfl

/-- For `a.vx ≠ 0`, `reachTime a x_f t` is independent of `t`. -/
theorem reachTime_eq {a : CorridorAircraft} (hvx : a.vx ≠ 0) (x_f t₁ t₂ : ℝ) :
    reachTime a x_f t₁ = reachTime a x_f t₂ := by
  simp only [reachTime_def, CorridorAircraft.x_def]; field_simp [hvx]; ring

/-- Specializing `reachTime_eq` to the aircraft's reference time `a.t0`. -/
theorem reachTime_const {a : CorridorAircraft} (hvx : a.vx ≠ 0) (x_f t : ℝ) :
    reachTime a x_f t = reachTime a x_f a.t0 :=
  reachTime_eq hvx x_f t a.t0

/-- Evaluating `a.x` at `reachTime a x_f t` gives `x_f` whenever `a.vx ≠ 0`. -/
theorem x_reachTime {a : CorridorAircraft} (hvx : a.vx ≠ 0) (x_f t : ℝ) :
    a.x (reachTime a x_f t) = x_f := by
  rw [reachTime_const hvx x_f t, CorridorAircraft.x_def, reachTime_def, CorridorAircraft.x_t0]
  field_simp [hvx]; ring

/-- `reachTime a G.L_m t` coincides with `exitTime G a t`. -/
theorem reachTime_Lm (G : CorridorGeometry) (a : CorridorAircraft) (t : ℝ) :
    reachTime a G.L_m t = exitTime G a t := rfl

/-- Travel-time additivity relating `exitTime G a t_q` and `reachTime a x_f t_q`. -/
theorem exitTime_eq_reachTime_add (G : CorridorGeometry) (a : CorridorAircraft) (x_f t_q : ℝ) :
    exitTime G a t_q = reachTime a x_f t_q + (G.L_m - x_f) / a.vx := by
  simp only [exitTime_def, reachTime_def]; rw [add_right_comm, ← add_div]; ring_nf

/-- If `0 < a.vx` and `t ≤ reachTime a x_f t_q`, then `a.x t ≤ x_f`. -/
theorem x_le_of_le_reachTime {a : CorridorAircraft} (hvx : 0 < a.vx) {x_f t_q t : ℝ}
    (ht : t ≤ reachTime a x_f t_q) : a.x t ≤ x_f := by
  have hsub := a.x_sub_x (reachTime a x_f t_q) t
  rw [x_reachTime hvx.ne' x_f t_q] at hsub
  linarith [mul_nonneg hvx.le (sub_nonneg.mpr ht)]

/-- Length `L_k(t) = h_k.x t - h_next.x t` of the candidate merging pair `(h_k, h_next)` at time
`t`. -/
@[expose] def pairLength (h_k h_next : CorridorAircraft) (t : ℝ) : ℝ :=
  h_k.x t - h_next.x t

/-- Definitional expansion of `pairLength`. -/
theorem pairLength_def (h_k h_next : CorridorAircraft) (t : ℝ) :
    pairLength h_k h_next t = h_k.x t - h_next.x t := rfl

/-- Instantiating `regulatedSpeed_preserves_separation` on `CorridorAircraft`: entering at `-G.L_o`
at time `t_e` with `regulatedSpeed G v_entry h_prev.vx (h_prev.x t_e)` maintains longitudinal
separation `≥ G.L_s` until `exitTime G h_prev t_e`. -/
theorem regulatedSpeed_corridorAircraft {G : CorridorGeometry} {v_entry : ℝ}
    {h_prev : CorridorAircraft} {t_e : ℝ} (hv_prev : 0 < h_prev.vx) (hx_lt : h_prev.x t_e < G.L_m)
    (hsep0 : -G.L_o + G.L_s ≤ h_prev.x t_e) :
    let h_curr : CorridorAircraft :=
      ⟨-G.L_o, G.corridorTopZ, regulatedSpeed G v_entry h_prev.vx (h_prev.x t_e), 0, t_e⟩
    ∀ t ∈ Set.Icc t_e (exitTime G h_prev t_e), G.L_s ≤ pairLength h_prev h_curr t := by
  intro h_curr t ht
  have hexit : exitTime G h_prev t_e = t_e + (G.L_m - h_prev.x t_e) / h_prev.vx := by
    rw [exitTime_def, add_comm]
  rw [hexit] at ht
  have hsep := regulatedSpeed_preserves_separation (v_entry := v_entry) hv_prev hx_lt hsep0 t ht
  have hp : h_prev.x t = h_prev.x t_e + h_prev.vx * (t - t_e) := by
    linarith [h_prev.x_sub_x t t_e]
  have hc : h_curr.x t =
      -G.L_o + regulatedSpeed G v_entry h_prev.vx (h_prev.x t_e) * (t - t_e) := rfl
  rw [pairLength_def, hp, hc]
  exact hsep

/-- Affine-in-time formula for `pairLength h_k h_next t` relative to any reference time `t₀`. -/
theorem pairLength_eq_linear (h_k h_next : CorridorAircraft) (t t₀ : ℝ) :
    pairLength h_k h_next t = pairLength h_k h_next t₀ + (h_k.vx - h_next.vx) * (t - t₀) := by
  simp only [pairLength_def]; linarith [h_k.x_sub_x t t₀, h_next.x_sub_x t t₀]

/-- **Pair-length monotonicity trichotomy (increasing regime)**: if `h_next.vx < h_k.vx`,
`pairLength` is strictly increasing in `t`. -/
theorem pairLength_strictMono {h_k h_next : CorridorAircraft} (hv : h_next.vx < h_k.vx) :
    StrictMono (pairLength h_k h_next) := by
  intro t₁ t₂ ht; rw [pairLength_eq_linear h_k h_next t₂ t₁]
  linarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr ht)]

/-- **Pair-length monotonicity trichotomy (decreasing regime)**: if `h_k.vx < h_next.vx`,
`pairLength` is strictly decreasing in `t`. -/
theorem pairLength_strictAnti {h_k h_next : CorridorAircraft} (hv : h_k.vx < h_next.vx) :
    StrictAnti (pairLength h_k h_next) := by
  intro t₁ t₂ ht; rw [pairLength_eq_linear h_k h_next t₂ t₁]
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hv) (sub_pos.mpr ht)]

/-- **Pair-length monotonicity trichotomy (constant regime)**: if `h_k.vx = h_next.vx`,
`pairLength` is constant in `t`. -/
theorem pairLength_const {h_k h_next : CorridorAircraft} (hv : h_k.vx = h_next.vx)
    (t₁ t₂ : ℝ) : pairLength h_k h_next t₁ = pairLength h_k h_next t₂ := by
  rw [pairLength_eq_linear h_k h_next t₁ t₂, hv, sub_self, zero_mul, add_zero]

/-- Whenever `h_next.vx ≤ h_k.vx`, `pairLength h_k h_next` is monotone. -/
theorem pairLength_mono {h_k h_next : CorridorAircraft} (hv : h_next.vx ≤ h_k.vx) :
    Monotone (pairLength h_k h_next) := by
  intro t₁ t₂ ht; rw [pairLength_eq_linear h_k h_next t₂ t₁]
  linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ht)]

/-- Whenever `h_k.vx ≤ h_next.vx`, `pairLength h_k h_next` is antitone. -/
theorem pairLength_anti {h_k h_next : CorridorAircraft} (hv : h_k.vx ≤ h_next.vx) :
    Antitone (pairLength h_k h_next) := by
  intro t₁ t₂ ht; rw [pairLength_eq_linear h_k h_next t₂ t₁]
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr ht)]

/-- **Safety principle**: the pair `(h_k, h_next)` maintains gap at least `2 * G.L_s` on the
open interval `(t_f, exitTime G h_k h_k.t0)`. -/
@[expose] def IsSafePair (G : CorridorGeometry) (h_k h_next : CorridorAircraft) (t_f : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo t_f (exitTime G h_k h_k.t0), 2 * G.L_s ≤ pairLength h_k h_next t

/-- Definitional expansion of `IsSafePair`. -/
theorem isSafePair_def (G : CorridorGeometry) (h_k h_next : CorridorAircraft) (t_f : ℝ) :
    IsSafePair G h_k h_next t_f ↔
      ∀ t ∈ Set.Ioo t_f (exitTime G h_k h_k.t0), 2 * G.L_s ≤ pairLength h_k h_next t :=
  Iff.rfl

/-- Characterization of `IsSafePair`. -/
theorem isSafePair_iff (G : CorridorGeometry) (h_k h_next : CorridorAircraft) (t_f : ℝ) :
    IsSafePair G h_k h_next t_f ↔
      ∀ t ∈ Set.Ioo t_f (exitTime G h_k h_k.t0), 2 * G.L_s ≤ pairLength h_k h_next t :=
  Iff.rfl

/-- Any merging pair vacuously satisfies `IsSafePair` at `t_f = exitTime G h_k h_k.t0`, since the
open interval `(T, T)` is empty. -/
theorem isSafePair_at_exitTime (G : CorridorGeometry) (h_k h_next : CorridorAircraft) :
    IsSafePair G h_k h_next (exitTime G h_k h_k.t0) := by
  intro t ht; simp at ht

/-- Whenever `h_next.vx ≤ h_k.vx` and the initial separation at `t_f` is at least `2 * G.L_s`,
`pairLength` is non-decreasing and `IsSafePair G h_k h_next t_f` holds. -/
theorem isSafePair_of_le_of_init {G : CorridorGeometry} {h_k h_next : CorridorAircraft}
    {t_f : ℝ} (hv : h_next.vx ≤ h_k.vx) (hinit : 2 * G.L_s ≤ pairLength h_k h_next t_f) :
    IsSafePair G h_k h_next t_f :=
  fun _ ht ↦ le_trans hinit ((pairLength_mono hv) ht.1.le)

/-- **Terminal safety check**: the gap at `exitTime G h_k h_k.t0` is at least `2 * G.L_s`. -/
@[expose] def PassesTerminalSafety (G : CorridorGeometry) (h_k h_next : CorridorAircraft) : Prop :=
  2 * G.L_s ≤ pairLength h_k h_next (exitTime G h_k h_k.t0)

/-- Definitional expansion of `PassesTerminalSafety`. -/
theorem passesTerminalSafety_def (G : CorridorGeometry) (h_k h_next : CorridorAircraft) :
    PassesTerminalSafety G h_k h_next ↔
      2 * G.L_s ≤ pairLength h_k h_next (exitTime G h_k h_k.t0) :=
  Iff.rfl

/-- Characterization of `PassesTerminalSafety`. -/
theorem passesTerminalSafety_iff (G : CorridorGeometry) (h_k h_next : CorridorAircraft) :
    PassesTerminalSafety G h_k h_next ↔
      2 * G.L_s ≤ pairLength h_k h_next (exitTime G h_k h_k.t0) :=
  Iff.rfl

/-- Virtual boundary gap guarantees: when `h₁.x t_q ≤ -2 * G.L_s`, `virtualLeadAgent` precedes
`h₁` by at least `2 * G.L_s` at `t_q`; when `-G.L_o + 2 * G.L_s ≤ h_last.x t_q`,
`virtualTrailAgent` trails `h_last` by at least `2 * G.L_s` at `t_q` and satisfies
`PassesTerminalSafety` whenever `0 < h_last.vx`. -/
theorem extendedObsList_virtual_gap (G : CorridorGeometry) (v_c_min t_q : ℝ)
    (h₁ h_last : CorridorAircraft) :
    (h₁.x t_q ≤ -2 * G.L_s →
      2 * G.L_s ≤ pairLength (virtualLeadAgent G v_c_min t_q) h₁ t_q) ∧
    (-G.L_o + 2 * G.L_s ≤ h_last.x t_q →
      2 * G.L_s ≤ pairLength h_last (virtualTrailAgent G h_last t_q) t_q ∧
      (0 < h_last.vx → PassesTerminalSafety G h_last (virtualTrailAgent G h_last t_q))) := by
  refine ⟨fun h1 ↦ ?_, fun hlast ↦ ⟨?_, fun hv ↦ ?_⟩⟩
  · rw [pairLength_def, virtualLeadAgent_def, CorridorAircraft.x_t0]
    linarith
  · rw [pairLength_def, virtualTrailAgent_def, CorridorAircraft.x_t0]
    linarith
  · rw [passesTerminalSafety_def, pairLength_def, x_exitTime G hv.ne' h_last.t0,
      virtualTrailAgent_def, CorridorAircraft.x_def, ← exitTime_const G hv.ne' t_q, exitTime_def]
    have hmul : h_last.vx * ((G.L_m - h_last.x t_q) / h_last.vx + t_q - t_q) =
        G.L_m - h_last.x t_q := by
      rw [add_sub_cancel_right]; exact mul_div_cancel₀ _ hv.ne'
    linarith

/-- Whenever `h_k.vx ≤ h_next.vx`, `PassesTerminalSafety` implies `IsSafePair` for every `t_f`. -/
theorem isSafePair_of_passesTerminalSafety {G : CorridorGeometry} {h_k h_next : CorridorAircraft}
    {t_f : ℝ} (hv : h_k.vx ≤ h_next.vx) (hp : PassesTerminalSafety G h_k h_next) :
    IsSafePair G h_k h_next t_f :=
  fun _ ht ↦ le_trans hp ((pairLength_anti hv) ht.2.le)

/-- Sharp endpoint characterization on any closed interval `[t_f, T_ter]` (`t_f ≤ T_ter`):
`pairLength` stays `≥ 2 * G.L_s` on `[t_f, T_ter]` if and only if it holds at both endpoints. -/
theorem pairLength_ge_Icc_iff {G : CorridorGeometry} {h_k h_next : CorridorAircraft}
    {t_f T_ter : ℝ} (hle : t_f ≤ T_ter) :
    (2 * G.L_s ≤ pairLength h_k h_next t_f ∧ 2 * G.L_s ≤ pairLength h_k h_next T_ter) ↔
      ∀ t ∈ Set.Icc t_f T_ter, 2 * G.L_s ≤ pairLength h_k h_next t := by
  constructor
  · rintro ⟨hf, hT⟩ t ht
    rw [pairLength_eq_linear h_k h_next t t_f]; rw [pairLength_eq_linear h_k h_next T_ter t_f] at hT
    rcases le_or_gt h_next.vx h_k.vx with hv | hv
    · linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ht.1)]
    · linarith [mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2 t_f) (sub_nonpos.mpr hv.le)]
  · intro h; exact ⟨h t_f (Set.left_mem_Icc.mpr hle), h T_ter (Set.right_mem_Icc.mpr hle)⟩

/-- **Erratum counterexample (terminal safety check when `h_next.vx < h_k.vx`)**: on the
benchmark `table2Geometry`, two cruising observation-zone aircraft with `h_next.vx < h_k.vx` and
gap `≥ L_s` everywhere on `[0, ∞)` satisfy `PassesTerminalSafety` (`pairLength = 120 ≥ 100` at
`exitTime = 60`), yet fail `IsSafePair` whenever `t_f = 20 < 60`. -/
theorem erratum_case1_terminal_safety_insufficient :
    ∃ (h_k h_next : CorridorAircraft) (t_f : ℝ),
      IsCorridorCruising table2Geometry h_k ∧ IsCorridorCruising table2Geometry h_next ∧
      inObservationZone table2Geometry 0 h_k ∧ inObservationZone table2Geometry 0 h_next ∧
      h_next.vx < h_k.vx ∧ (∀ t ≥ 0, table2Geometry.L_s ≤ pairLength h_k h_next t) ∧
      0 < t_f ∧ t_f < exitTime table2Geometry h_k h_k.t0 ∧
      PassesTerminalSafety table2Geometry h_k h_next ∧
      ¬ IsSafePair table2Geometry h_k h_next t_f := by
  have hLm : table2Geometry.L_m = 1050 := rfl
  have hLo : table2Geometry.L_o = 600 := rfl
  have hLs : table2Geometry.L_s = 50 := rfl
  let h_k : CorridorAircraft := ⟨-150, table2Geometry.corridorTopZ, 20, 0, 0⟩
  let h_next : CorridorAircraft := ⟨-210, table2Geometry.corridorTopZ, 19, 0, 0⟩
  refine ⟨h_k, h_next, 20, (isCorridorCruising_iff table2Geometry h_k).mpr ⟨rfl, rfl, by norm_num⟩,
    (isCorridorCruising_iff table2Geometry h_next).mpr ⟨rfl, rfl, by norm_num⟩, ?_, ?_,
    by norm_num [h_k, h_next], ?_, by norm_num, ?_, ?_, ?_⟩
  · simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, hLo, h_k]
    norm_num
  · simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, hLo, h_next]
    norm_num
  · intro t _; simp only [pairLength_def, CorridorAircraft.x_def, hLs, h_k, h_next]; linarith
  · simp only [exitTime_def, CorridorAircraft.x_def, hLm, h_k]; norm_num
  · simp only [passesTerminalSafety_def, exitTime_def, pairLength_def,
      CorridorAircraft.x_def, hLm, hLs, h_k, h_next]; norm_num
  · intro hsafe
    have h30 : (30 : ℝ) ∈ Set.Ioo (20 : ℝ) (exitTime table2Geometry h_k h_k.t0) := by
      simp only [Set.mem_Ioo, exitTime_def, CorridorAircraft.x_def, hLm, h_k]; norm_num
    have hgap := hsafe 30 h30
    simp only [pairLength_def, CorridorAircraft.x_def, hLs, h_k, h_next] at hgap; norm_num at hgap

end ExitTimeAndPairSafety

end Papers.arxiv_2508_15395
