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

public import Papers.arxiv_2501_01969.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push

/-!
# Finite Determinacy, Optimal Value, and Parameter Reductions for Tuple Conflict Voting

Formalizes the game-theoretic foundations used in Section 4 (`main.tex:548-588`) of
Alexander Kozachinskiy, Alexander Shen, and Tomasz Steifer,
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`):

* Finite perfect-information determinacy of tuple `C`-conflict perpetual voting
  (`tuple_game_determinacy`, `main.tex:554`).
* The minimal guaranteed dissatisfaction `minTupleDissat k N T C hk` (`D_{n,t,c}` in
  `main.tex:551`).
* Monotonicity of `minTupleDissat` in `(N, T, C)` (`minTupleDissat_mono`, `main.tex:548-549`).
* Reduction of the horizon `T` to `min T (C * N ^ k)` by satisfying all agents in every unanimous
  round (`minTupleDissat_le_min_T`, `main.tex:587`).

## Main definitions

* `Papers.arxiv_2501_01969.minTupleDissat`: minimal integer dissatisfaction `D` achievable by a
  Decision Maker strategy in tuple `C`-conflict perpetual voting.

## Main results

* `Papers.arxiv_2501_01969.tuple_game_determinacy`: determinacy of tuple `C`-conflict perpetual
  voting.
* `Papers.arxiv_2501_01969.exists_winning_adv_of_minTupleDissat_pos`: existence of a valid tuple
  `C`-conflict Adversary strategy forcing dissatisfaction at least `minTupleDissat`.
* `Papers.arxiv_2501_01969.minTupleDissat_mono`: monotonicity in `(N, T, C)`.
* `Papers.arxiv_2501_01969.minTupleDissat_le_min_T`: reduction to `min T (C * N ^ k)` rounds.
-/

public section

namespace Papers.arxiv_2501_01969

/-! ### Finite Perfect-Information Determinacy (`main.tex:554`) -/

private def TupleGameDM (k N C D rem : ℕ)
    (dis : Fin N → ℕ) (conf : (Fin k → Fin N) → ℕ) : Prop :=
  ∃ σ : DMStrategy k N,
    ∀ S : Fin rem → Profile k N,
      (∀ a : Fin k → Fin N, conf a + tupleConflictCount S a ≤ C) →
      ∀ i : Fin N, dis i + dissatisfaction (playOfProfiles σ S) i ≤ D

private def TupleGameAdv (k N C D rem : ℕ)
    (dis : Fin N → ℕ) (conf : (Fin k → Fin N) → ℕ) : Prop :=
  ∃ τ : AdvStrategy k N,
    (∀ θ : Fin rem → Fin k, ∀ a : Fin k → Fin N,
      conf a + tupleConflictCount (profilesOfAdv τ θ) a ≤ C) ∧
    (∀ θ : Fin rem → Fin k, ∃ i : Fin N,
      D < dis i +
        (Finset.univ.filter fun r : Fin rem ↦ θ r ∉ profilesOfAdv τ θ r i).card)

private theorem card_filter_fin_succ {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (Finset.univ.filter fun r : Fin m ↦ P r.succ).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ]

private theorem tupleConflictCount_succ {k N m : ℕ} (S : Fin (m + 1) → Profile k N)
    (a : Fin k → Fin N) :
    tupleConflictCount S a =
      (if TupleInConflict (S 0) a then 1 else 0) + tupleConflictCount (S ∘ Fin.succ) a := by
  rw [tupleConflictCount_eq_card, tupleConflictCount_eq_card]
  exact card_filter_fin_succ (fun r : Fin (m + 1) ↦ TupleInConflict (S r) a)

private theorem tuple_game_determinacy_aux {k N C D : ℕ} (hk : 0 < k) :
    ∀ (rem : ℕ) (dis : Fin N → ℕ) (conf : (Fin k → Fin N) → ℕ),
      (∀ a : Fin k → Fin N, conf a ≤ C) →
      TupleGameDM k N C D rem dis conf ∨ TupleGameAdv k N C D rem dis conf := by
  intro rem
  induction rem with
  | zero =>
      intro dis conf hconf
      by_cases hD : ∀ i : Fin N, dis i ≤ D
      · left
        refine ⟨fun _ _ ↦ ⟨0, hk⟩, fun S _ i ↦ ?_⟩
        have h0 : dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, hk⟩) S) i = 0 :=
          Nat.eq_zero_of_le_zero (dissatisfaction_le_rounds _ i)
        have hDi := hD i
        omega
      · push Not at hD
        obtain ⟨i₀, hi₀⟩ := hD
        right
        refine ⟨fun _ ↦ allApprove k N, fun θ a ↦ ?_, fun θ ↦ ⟨i₀, ?_⟩⟩
        · have h0 : tupleConflictCount (profilesOfAdv (fun _ ↦ allApprove k N) θ) a = 0 := by
            rw [tupleConflictCount_eq_card]; simp
          have hca := hconf a
          omega
        · simpa using hi₀
  | succ rem ih =>
      intro dis conf hconf
      classical
      let IsLegal : Profile k N → Prop :=
        fun p ↦ ∀ a : Fin k → Fin N, conf a + (if TupleInConflict p a then 1 else 0) ≤ C
      let dis' : Profile k N → Fin k → Fin N → ℕ :=
        fun p θ₀ i ↦ dis i + if θ₀ ∉ p i then 1 else 0
      let conf' : Profile k N → (Fin k → Fin N) → ℕ :=
        fun p a ↦ conf a + if TupleInConflict p a then 1 else 0
      by_cases hDM : ∀ p : Profile k N, IsLegal p →
          ∃ θ₀ : Fin k, TupleGameDM k N C D rem (dis' p θ₀) (conf' p)
      · left
        let σ : DMStrategy k N := fun hist p ↦
          match hist with
          | [] => if hp : IsLegal p then (hDM p hp).choose else ⟨0, hk⟩
          | (p₀, _) :: rest =>
              if hp₀ : IsLegal p₀ then (hDM p₀ hp₀).choose_spec.choose rest p else ⟨0, hk⟩
        refine ⟨σ, fun S hS i ↦ ?_⟩
        have hp₀ : IsLegal (S 0) := fun a ↦ by
          have ha := hS a
          rw [tupleConflictCount_succ] at ha
          omega
        let θ₀ : Fin k := (hDM (S 0) hp₀).choose
        let σ_sub : DMStrategy k N := (hDM (S 0) hp₀).choose_spec.choose
        have hσ_sub := (hDM (S 0) hp₀).choose_spec.choose_spec
        have hhist : ∀ (t : ℕ) (ht : t ≤ rem),
            historyOfProfiles σ S (t + 1) (Nat.succ_le_succ ht) =
              (S 0, θ₀) :: historyOfProfiles σ_sub (S ∘ Fin.succ) t ht := by
          intro t
          induction t with
          | zero =>
              intro ht
              rw [historyOfProfiles_succ, historyOfProfiles_zero, historyOfProfiles_zero]
              simp only [List.nil_append]
              have h0 : (⟨0, Nat.succ_le_succ ht⟩ : Fin (rem + 1)) = 0 := rfl
              rw [h0]
              simp only [σ, hp₀, ↓reduceDIte, θ₀]
          | succ t iht =>
              intro ht
              rw [historyOfProfiles_succ σ S (t + 1) (Nat.succ_le_succ ht),
                iht (Nat.le_of_succ_le ht),
                historyOfProfiles_succ σ_sub (S ∘ Fin.succ) t ht,
                List.cons_append]
              congr 1
              simp only [σ, hp₀, ↓reduceDIte, Function.comp_apply, Fin.succ_mk, σ_sub]
        have hch0 : (playOfProfiles σ S).choices 0 = θ₀ := by
          rw [playOfProfiles_choices]
          simp only [Fin.val_zero, historyOfProfiles_zero, σ, hp₀, ↓reduceDIte, θ₀]
        have hch_succ : ∀ r : Fin rem,
            (playOfProfiles σ S).choices r.succ =
              (playOfProfiles σ_sub (S ∘ Fin.succ)).choices r := by
          intro r
          rw [playOfProfiles_choices, playOfProfiles_choices]
          have hh := hhist r.val (Nat.le_of_lt r.isLt)
          change σ (historyOfProfiles σ S (r.val + 1) (Nat.succ_le_succ (Nat.le_of_lt r.isLt)))
              (S r.succ) = _
          rw [hh]
          simp only [σ, hp₀, ↓reduceDIte, Function.comp_apply, σ_sub]
        have hdis_split : dissatisfaction (playOfProfiles σ S) i =
            (if θ₀ ∉ S 0 i then 1 else 0) +
              dissatisfaction (playOfProfiles σ_sub (S ∘ Fin.succ)) i := by
          rw [dissatisfaction_eq_card, dissatisfaction_eq_card,
            card_filter_fin_succ (fun r : Fin (rem + 1) ↦
              (playOfProfiles σ S).choices r ∉ (playOfProfiles σ S).profiles r i)]
          simp only [playOfProfiles_profiles, hch0, hch_succ, Function.comp_apply]
        have hconf_sub : ∀ a : Fin k → Fin N,
            conf' (S 0) a + tupleConflictCount (S ∘ Fin.succ) a ≤ C := fun a ↦ by
          have ha := hS a
          rw [tupleConflictCount_succ] at ha
          dsimp only [conf']
          omega
        have hsub_le : dis i + (if θ₀ ∉ S 0 i then 1 else 0) +
            dissatisfaction (playOfProfiles σ_sub (S ∘ Fin.succ)) i ≤ D :=
          hσ_sub (S ∘ Fin.succ) hconf_sub i
        omega
      · push Not at hDM
        obtain ⟨p₀, hp₀, hnoDM⟩ := hDM
        have hAdv : ∀ θ₀ : Fin k, TupleGameAdv k N C D rem (dis' p₀ θ₀) (conf' p₀) := fun θ₀ ↦ by
          rcases ih (dis' p₀ θ₀) (conf' p₀) hp₀ with hdm | hadv
          · exact absurd hdm (hnoDM θ₀)
          · exact hadv
        let τ : AdvStrategy k N := fun hist ↦
          match hist with
          | [] => p₀
          | θ₀ :: rest => (hAdv θ₀).choose rest
        have hprof0 : ∀ θ : Fin (rem + 1) → Fin k, profilesOfAdv τ θ 0 = p₀ := fun θ ↦ by
          simp [profilesOfAdv_apply, τ]
        have hprof_succ : ∀ (θ : Fin (rem + 1) → Fin k) (r : Fin rem),
            profilesOfAdv τ θ r.succ =
              profilesOfAdv (hAdv (θ 0)).choose (θ ∘ Fin.succ) r := by
          intro θ r
          rw [profilesOfAdv_apply, profilesOfAdv_apply]
          have hofFn :
              (List.ofFn fun j : Fin r.succ.val ↦ θ ⟨j.val, lt_trans j.isLt r.succ.isLt⟩) =
                θ 0 :: List.ofFn fun j : Fin r.val ↦
                  (θ ∘ Fin.succ) ⟨j.val, lt_trans j.isLt r.isLt⟩ := by
            apply List.ext_getElem
            · simp
            · intro idx h1 _
              simp only [List.getElem_ofFn]
              cases idx with
              | zero => rfl
              | succ m =>
                  simp only [List.getElem_cons_succ, List.getElem_ofFn, Function.comp_apply,
                    Fin.succ_mk]
          rw [hofFn]
        right
        refine ⟨τ, fun θ a ↦ ?_, fun θ ↦ ?_⟩
        · have hsub := (hAdv (θ 0)).choose_spec.1 (θ ∘ Fin.succ) a
          have hsplit := tupleConflictCount_succ (profilesOfAdv τ θ) a
          have hcomp : profilesOfAdv τ θ ∘ Fin.succ =
              profilesOfAdv (hAdv (θ 0)).choose (θ ∘ Fin.succ) := by
            funext r; exact hprof_succ θ r
          rw [hprof0, hcomp] at hsplit
          dsimp only [conf'] at hsub
          omega
        · obtain ⟨i, hi⟩ := (hAdv (θ 0)).choose_spec.2 (θ ∘ Fin.succ)
          refine ⟨i, ?_⟩
          rw [card_filter_fin_succ (fun r : Fin (rem + 1) ↦ θ r ∉ profilesOfAdv τ θ r i)]
          simp only [hprof0, hprof_succ]
          dsimp only [dis', Function.comp_apply] at hi
          omega

/-- **Finite perfect-information determinacy** (`main.tex:554`):
For every `k ≥ 1`, `N`, `T`, `C`, and `D`, either there exists a Decision Maker strategy
guaranteeing dissatisfaction at most `D` in tuple `C`-conflict perpetual voting, or there exists
a valid tuple `C`-conflict Adversary strategy forcing some agent to have dissatisfaction strictly
greater than `D` against every choice sequence. -/
theorem tuple_game_determinacy {k N T C D : ℕ} (hk : 0 < k) :
    (∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C (D : ℝ)) ∨
    (∃ τ : AdvStrategy k N, IsValidTupleAdvStrategy C T τ ∧
      ∀ θ : Fin T → Fin k, ∃ i : Fin N,
        D < (Finset.univ.filter fun r : Fin T ↦ θ r ∉ profilesOfAdv τ θ r i).card) := by
  rcases tuple_game_determinacy_aux (k := k) (N := N) (C := C) (D := D) hk T
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le C) with ⟨σ, hσ⟩ | ⟨τ, hτ_valid, hτ_win⟩
  · left
    refine ⟨σ, ?_⟩
    rw [tupleGuaranteesDissatisfaction_iff]
    intro S hS i
    have hle := hσ S (fun a ↦ by
      simpa using (tupleConflictCount_le_tupleConflictNumber S a).trans hS) i
    exact_mod_cast (by simpa using hle : dissatisfaction (playOfProfiles σ S) i ≤ D)
  · right
    refine ⟨τ, ?_, fun θ ↦ ?_⟩
    · rw [isValidTupleAdvStrategy_iff]
      intro θ
      rw [tupleConflictNumber_le_iff]
      intro a
      simpa using hτ_valid θ a
    · obtain ⟨i, hi⟩ := hτ_win θ
      exact ⟨i, by simpa using hi⟩

/-! ### Minimal Guaranteed Dissatisfaction `D(k, N, T, C)` (`main.tex:551`) -/

private theorem exists_tuple_dissat_le_rounds (k N T C : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C (D : ℝ) := by
  refine ⟨T, fun _ _ ↦ ⟨0, hk⟩, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S _ i
  exact_mod_cast dissatisfaction_le_rounds (playOfProfiles (fun _ _ ↦ ⟨0, hk⟩) S) i

/-- Minimal integer dissatisfaction `D` such that a Decision Maker strategy guarantees
dissatisfaction at most `D` in tuple `C`-conflict perpetual voting with `k` options, `N` agents,
and `T` rounds (`D_{n,t,c}` in `main.tex:551`). -/
noncomputable def minTupleDissat (k N T C : ℕ) (hk : 0 < k) : ℕ := by
  classical
  exact Nat.find (exists_tuple_dissat_le_rounds k N T C hk)

theorem exists_strategy_minTupleDissat {k N T C : ℕ} (hk : 0 < k) :
    ∃ σ : DMStrategy k N,
      TupleGuaranteesDissatisfaction σ T C (minTupleDissat k N T C hk : ℝ) := by
  classical
  exact Nat.find_spec (exists_tuple_dissat_le_rounds k N T C hk)

theorem minTupleDissat_le {k N T C D : ℕ} (hk : 0 < k)
    (h : ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C (D : ℝ)) :
    minTupleDissat k N T C hk ≤ D := by
  classical
  exact Nat.find_min' (exists_tuple_dissat_le_rounds k N T C hk) h

theorem minTupleDissat_le_rounds {k N T C : ℕ} (hk : 0 < k) :
    minTupleDissat k N T C hk ≤ T := by
  refine minTupleDissat_le hk ⟨fun _ _ ↦ ⟨0, hk⟩, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S _ i
  exact_mod_cast dissatisfaction_le_rounds _ i

theorem minTupleDissat_zero_conflict {k N T : ℕ} (hk : 0 < k) :
    minTupleDissat k N T 0 hk = 0 := by
  apply Nat.eq_zero_of_le_zero
  obtain ⟨σ, hσ⟩ := exists_strategy_zero_conflict (N := N) (T := T) hk
  exact minTupleDissat_le hk ⟨σ, by simpa using hσ⟩

/-- Whenever `0 < minTupleDissat k N T C hk`, there exists a valid tuple `C`-conflict Adversary
strategy forcing dissatisfaction at least `minTupleDissat k N T C hk` against every choice
sequence (`main.tex:554`). -/
theorem exists_winning_adv_of_minTupleDissat_pos {k N T C : ℕ} (hk : 0 < k)
    (hpos : 0 < minTupleDissat k N T C hk) :
    ∃ τ : AdvStrategy k N, IsValidTupleAdvStrategy C T τ ∧
      ∀ θ : Fin T → Fin k, ∃ i : Fin N,
        minTupleDissat k N T C hk ≤
          (Finset.univ.filter fun r : Fin T ↦ θ r ∉ profilesOfAdv τ θ r i).card := by
  let D := minTupleDissat k N T C hk
  rcases tuple_game_determinacy (k := k) (N := N) (T := T) (C := C) (D := D - 1) hk with hDM | hAdv
  · have hle : D ≤ D - 1 := minTupleDissat_le hk hDM
    omega
  · obtain ⟨τ, hvalid, hwin⟩ := hAdv
    refine ⟨τ, hvalid, fun θ ↦ ?_⟩
    obtain ⟨i, hi⟩ := hwin θ
    exact ⟨i, by omega⟩

/-! ### Parameter Monotonicity (`main.tex:548-549`) -/

/-- Pad a profile on `N₁` agents to `N₂ ≥ N₁` agents by making all extra agents approve all
options. -/
private def padProfile {k N₁ N₂ : ℕ} (p : Profile k N₁) : Profile k N₂ :=
  fun i ↦ if h : i.val < N₁ then p ⟨i.val, h⟩ else Finset.univ

/-- Monotonicity of `minTupleDissat` in `(N, T, C)` (`main.tex:548-549`):
any bound valid for `(N₂, T₂, C₂)` with `N₁ ≤ N₂`, `T₁ ≤ T₂`, `C₁ ≤ C₂` also holds for
`(N₁, T₁, C₁)`. -/
theorem minTupleDissat_mono {k N₁ N₂ T₁ T₂ C₁ C₂ : ℕ} (hk : 0 < k)
    (hN : N₁ ≤ N₂) (hT : T₁ ≤ T₂) (hC : C₁ ≤ C₂) :
    minTupleDissat k N₁ T₁ C₁ hk ≤ minTupleDissat k N₂ T₂ C₂ hk := by
  obtain ⟨σ₂, hσ₂⟩ := exists_strategy_minTupleDissat (k := k) (N := N₂) (T := T₂) (C := C₂) hk
  rw [tupleGuaranteesDissatisfaction_iff] at hσ₂
  let liftHist : List (Profile k N₁ × Fin k) → List (Profile k N₂ × Fin k) :=
    fun hist ↦ hist.map fun rc ↦ (padProfile rc.1, rc.2)
  let σ₁ : DMStrategy k N₁ := fun hist p ↦ σ₂ (liftHist hist) (padProfile p)
  refine minTupleDissat_le hk ⟨σ₁, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S₁ hS₁ i
  let S₂ : Fin T₂ → Profile k N₂ :=
    fun r ↦ if h : r.val < T₁ then padProfile (S₁ ⟨r.val, h⟩) else allApprove k N₂
  have hS₂_conf : tupleConflictNumber S₂ ≤ C₂ := by
    rw [tupleConflictNumber_le_iff]
    intro a
    by_cases hall : ∀ θ : Fin k, (a θ).val < N₁
    · let a₁ : Fin k → Fin N₁ := fun θ ↦ ⟨(a θ).val, hall θ⟩
      rw [tupleConflictCount_eq_card]
      let emb : Fin T₁ → Fin T₂ := fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hT⟩
      have hsub :
          (Finset.univ.filter fun r : Fin T₂ ↦ TupleInConflict (S₂ r) a) ⊆
            (Finset.univ.filter fun r : Fin T₁ ↦ TupleInConflict (S₁ r) a₁).image emb := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hrlt : r.val < T₁ := by
          by_contra hge
          have hEq : S₂ r = allApprove k N₂ := by simp [S₂, hge]
          rw [hEq] at hr
          exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (hr.2 ⟨0, hk⟩)
        refine Finset.mem_image.mpr ⟨⟨r.val, hrlt⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun θ ↦ ?_⟩
        have hni := hr.2 θ
        simp only [S₂, hrlt, ↓reduceDIte, padProfile, hall θ] at hni
        exact hni
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hle1 : (Finset.univ.filter fun r : Fin T₁ ↦ TupleInConflict (S₁ r) a₁).card ≤ C₁ := by
        rw [← tupleConflictCount_eq_card]
        exact (tupleConflictCount_le_tupleConflictNumber S₁ a₁).trans hS₁
      exact (hcard.trans hle1).trans hC
    · push Not at hall
      obtain ⟨θ₀, hθ₀⟩ := hall
      have hzero : tupleConflictCount S₂ a = 0 := by
        rw [tupleConflictCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hc
        have hni := hc θ₀
        by_cases hrlt : r.val < T₁
        · have hnot : ¬ (a θ₀).val < N₁ := by omega
          simp only [S₂, hrlt, ↓reduceDIte, padProfile, hnot] at hni
          exact hni (Finset.mem_univ _)
        · simp only [S₂, hrlt, ↓reduceDIte] at hni
          exact hni (mem_allApprove _ _)
      omega
  have hhist : ∀ (t : ℕ) (ht : t ≤ T₁),
      historyOfProfiles σ₂ S₂ t (ht.trans hT) = liftHist (historyOfProfiles σ₁ S₁ t ht) := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [historyOfProfiles_zero, historyOfProfiles_zero]
        rfl
    | succ t ih =>
        intro ht
        rw [historyOfProfiles_succ, historyOfProfiles_succ, ih (Nat.le_of_succ_le ht)]
        simp only [liftHist, List.map_append, List.map_cons, List.map_nil]
        have htlt : t < T₁ := Nat.lt_of_succ_le ht
        have hSr : S₂ ⟨t, ht.trans hT⟩ = padProfile (S₁ ⟨t, ht⟩) := by
          simp only [S₂, htlt, ↓reduceDIte]
        rw [hSr]
  have hch : ∀ r : Fin T₁,
      (playOfProfiles σ₁ S₁).choices r =
        (playOfProfiles σ₂ S₂).choices ⟨r.val, lt_of_lt_of_le r.isLt hT⟩ := by
    intro r
    rw [playOfProfiles_choices, playOfProfiles_choices, hhist r.val (Nat.le_of_lt r.isLt)]
    have hSr : S₂ ⟨r.val, lt_of_lt_of_le r.isLt hT⟩ = padProfile (S₁ r) := by
      simp only [S₂, r.isLt, ↓reduceDIte]
    rw [hSr]
  let i₂ : Fin N₂ := ⟨i.val, lt_of_lt_of_le i.isLt hN⟩
  have hdis_le : dissatisfaction (playOfProfiles σ₁ S₁) i ≤
      dissatisfaction (playOfProfiles σ₂ S₂) i₂ := by
    rw [dissatisfaction_eq_card, dissatisfaction_eq_card]
    let f : Fin T₁ → Fin T₂ := fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hT⟩
    have hfinj : Function.Injective f := fun r₁ r₂ h ↦
      Fin.ext (congrArg (Fin.val : Fin T₂ → ℕ) h)
    rw [← Finset.card_image_of_injective _ hfinj]
    refine Finset.card_le_card fun r₂ hr₂ ↦ ?_
    rcases Finset.mem_image.mp hr₂ with ⟨r₁, hr₁, rfl⟩
    rw [Finset.mem_filter] at hr₁ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [playOfProfiles_profiles] at hr₁ ⊢
    rw [← hch r₁]
    simp only [f, S₂, r₁.isLt, ↓reduceDIte, padProfile, i₂, i.isLt]
    exact hr₁.2
  exact (Nat.cast_le.mpr hdis_le).trans (hσ₂ S₂ hS₂_conf i₂)

/-! ### Horizon Reduction `T ↦ min T (C * N ^ k)` (`main.tex:587`) -/

/-- Horizon reduction (`main.tex:587`): skipping rounds that admit a universally approved option
shows that the minimal guaranteed dissatisfaction over `T` rounds is at most that over
`min T (C * N ^ k)` rounds. -/
theorem minTupleDissat_le_min_T {k N T C : ℕ} (hk : 0 < k) :
    minTupleDissat k N T C hk ≤ minTupleDissat k N (min T (C * N ^ k)) C hk := by
  classical
  let T₀ := min T (C * N ^ k)
  obtain ⟨σ₀, hσ₀⟩ := exists_strategy_minTupleDissat (k := k) (N := N) (T := T₀) (C := C) hk
  rw [tupleGuaranteesDissatisfaction_iff] at hσ₀
  let HasUniv : Profile k N → Prop := fun p ↦ ∃ θ : Fin k, ∀ i : Fin N, θ ∈ p i
  let filterHist : List (Profile k N × Fin k) → List (Profile k N × Fin k) :=
    fun hist ↦ hist.filter fun rc ↦ decide (¬ HasUniv rc.1)
  have hfilt_nil : filterHist [] = [] := rfl
  have hfilt_app : ∀ h rc, filterHist (h ++ [rc]) =
      filterHist h ++ if ¬ HasUniv rc.1 then [rc] else [] := fun h rc ↦ by
    dsimp only [filterHist]
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hnu : ¬ HasUniv rc.1 <;> simp [hnu]
  let σ : DMStrategy k N := fun hist p ↦
    if h : HasUniv p then h.choose else σ₀ (filterHist hist) p
  refine minTupleDissat_le hk ⟨σ, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  let confRounds : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ ¬ HasUniv (S r)
  have hconf_card_le_CNk : confRounds.card ≤ C * N ^ k := by
    have hsub : confRounds ⊆
        Finset.univ.biUnion fun a : Fin k → Fin N ↦
          Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a := by
      intro r hr
      rw [Finset.mem_filter] at hr
      have hnot : ∀ θ : Fin k, ∃ j : Fin N, θ ∉ S r j := by
        have h := hr.2
        dsimp only [HasUniv] at h
        push Not at h
        exact h
      obtain ⟨a, ha⟩ := exists_tupleInConflict_of_not_universal hnot
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, ha⟩⟩
    calc
      confRounds.card
          ≤ (Finset.univ.biUnion fun a : Fin k → Fin N ↦
              Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ a : Fin k → Fin N,
            (Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) a).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin k → Fin N, C := Finset.sum_le_sum fun a _ ↦ by
            rw [← tupleConflictCount_eq_card]
            exact (tupleConflictCount_le_tupleConflictNumber S a).trans hS
      _ = C * N ^ k := by
            simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hconf_card_le_T : confRounds.card ≤ T :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hconf_le_T₀ : confRounds.card ≤ T₀ := le_min hconf_card_le_T hconf_card_le_CNk
  let L : List (Fin T) := confRounds.sort (· ≤ ·)
  have hLlen : L.length = confRounds.card := Finset.length_sort (· ≤ ·)
  have hLnodup : L.Nodup := Finset.sort_nodup confRounds (· ≤ ·)
  have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort confRounds (· ≤ ·)
  have hLlt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hLle ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hLle a b ha hb hab) fun heq ↦
      Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hLnodup).mp heq)
  let S₀ : Fin T₀ → Profile k N := fun j ↦
    if h : j.val < L.length then S (L[j.val]'h) else allApprove k N
  have hS₀_conf : tupleConflictNumber S₀ ≤ C := by
    rw [tupleConflictNumber_le_iff]
    intro a
    have hcard : tupleConflictCount S₀ a ≤ tupleConflictCount S a := by
      rw [tupleConflictCount_eq_card, tupleConflictCount_eq_card]
      have hlt_of_mem : ∀ j : Fin T₀, TupleInConflict (S₀ j) a → j.val < L.length := by
        intro j hj
        by_contra hge
        have hEq : S₀ j = allApprove k N := by simp [S₀, hge]
        rw [hEq] at hj
        exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (hj ⟨0, hk⟩)
      by_cases hT0 : T = 0
      · subst hT0
        have hT₀0 : T₀ = 0 := by simp [T₀]
        simp [hT₀0]
      · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
        refine Finset.card_le_card_of_injOn
          (fun j : Fin T₀ ↦ if h : j.val < L.length then L[j.val]'h else (⟨0, hTpos⟩ : Fin T))
          ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          have hlt := hlt_of_mem j hj.2
          simp only [hlt, ↓reduceDIte]
          exact ⟨Finset.mem_univ _, by simpa [S₀, hlt] using hj.2⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          have h1 := hlt_of_mem j₁ hj₁.2
          have h2 := hlt_of_mem j₂ hj₂.2
          simp only [h1, h2, ↓reduceDIte] at heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp heq)
    exact hcard.trans ((tupleConflictCount_le_tupleConflictNumber S a).trans hS)
  let cnt : ℕ → ℕ := fun t ↦ (confRounds.filter fun r : Fin T ↦ r.val < t).card
  have hcnt_le : ∀ t : ℕ, cnt t ≤ L.length := fun t ↦ by
    rw [hLlen]
    exact Finset.card_filter_le _ _
  have hL_lt_iff : ∀ (j : ℕ) (hj : j < L.length) (t : ℕ),
      (L[j]'hj).val < t ↔ j < cnt t := by
    intro j hj t
    have htake : (L.filter fun r : Fin T ↦ decide (r.val < t)).length = cnt t := by
      have hnd : (L.filter fun r : Fin T ↦ decide (r.val < t)).Nodup := hLnodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext r
      simp [L]
    have hprefix : L.filter (fun r : Fin T ↦ decide (r.val < t)) = L.take (cnt t) := by
      have h1 : ∀ (l : List (Fin T)), l.Pairwise (· < ·) →
          l.filter (fun r : Fin T ↦ decide (r.val < t)) =
            l.take (l.filter (fun r : Fin T ↦ decide (r.val < t))).length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
            rw [List.pairwise_cons] at hl
            by_cases ha : a.val < t
            · rw [List.filter_cons_of_pos (p := fun r : Fin T ↦ decide (r.val < t))
                  (decide_eq_true ha), List.length_cons, List.take_succ_cons, ← ih hl.2]
            · have hnone : l.filter (fun r : Fin T ↦ decide (r.val < t)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro b hb
                have hab : a < b := hl.1 b hb
                simp only [decide_eq_true_eq]
                omega
              rw [List.filter_cons_of_neg (p := fun r : Fin T ↦ decide (r.val < t)) (by simp [ha]),
                hnone]
              simp
      rw [← htake]
      exact h1 L hLlt
    have hmem_iff : (L[j]'hj).val < t ↔ L[j]'hj ∈ L.take (cnt t) := by
      rw [← hprefix, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨List.getElem_mem hj, h⟩, fun h ↦ h.2⟩
    rw [hmem_iff]
    constructor
    · intro hmem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      rw [List.length_take, Nat.min_eq_left (hcnt_le t)] at hidx
      rw [List.getElem_take] at hget
      have hjeq : idx = j := (List.Nodup.getElem_inj_iff hLnodup).mp hget
      omega
    · intro hlt
      have hidx : j < (L.take (cnt t)).length := by
        rw [List.length_take, Nat.min_eq_left (hcnt_le t)]; exact hlt
      have hget : (L.take (cnt t))[j]'hidx = L[j]'hj := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hidx
  have hcnt_succ_mem : ∀ (t : ℕ) (ht : t < T), ¬ HasUniv (S ⟨t, ht⟩) →
      cnt (t + 1) = cnt t + 1 ∧ ∃ hj : cnt t < L.length, L[cnt t]'hj = ⟨t, ht⟩ := by
    intro t ht hnu
    have hmem : ⟨t, ht⟩ ∈ confRounds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu⟩
    have hsplit : confRounds.filter (fun r : Fin T ↦ r.val < t + 1) =
        insert ⟨t, ht⟩ (confRounds.filter fun r : Fin T ↦ r.val < t) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hr, hlt⟩
        by_cases hrt : r.val < t
        · exact Or.inr ⟨hr, hrt⟩
        · exact Or.inl (Fin.ext (show r.val = t by omega))
      · rintro (rfl | ⟨hr, hlt⟩)
        · exact ⟨hmem, Nat.lt_succ_self t⟩
        · exact ⟨hr, by omega⟩
    have hnot : (⟨t, ht⟩ : Fin T) ∉ confRounds.filter (fun r : Fin T ↦ r.val < t) := by
      simp
    have hcard : cnt (t + 1) = cnt t + 1 := by
      dsimp only [cnt]
      rw [hsplit, Finset.card_insert_of_notMem hnot]
    have hmemL : (⟨t, ht⟩ : Fin T) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmemL
    have hj_lt : j < cnt (t + 1) :=
      (hL_lt_iff j hj (t + 1)).mp (by rw [hget]; exact Nat.lt_succ_self t)
    have hj_nlt : ¬ j < cnt t := fun hlt ↦ by
      have := (hL_lt_iff j hj t).mpr hlt
      rw [hget] at this
      exact Nat.lt_irrefl t this
    have hjeq : j = cnt t := by omega
    subst hjeq
    exact ⟨hcard, hj, hget⟩
  have hcnt_succ_notMem : ∀ (t : ℕ) (ht : t < T), HasUniv (S ⟨t, ht⟩) →
      cnt (t + 1) = cnt t := by
    intro t ht hu
    dsimp only [cnt]
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hlt⟩
      refine ⟨hr, ?_⟩
      by_contra hge
      have hreq : r = ⟨t, ht⟩ := Fin.ext (show r.val = t by omega)
      subst hreq
      exact (Finset.mem_filter.mp hr).2 hu
    · rintro ⟨hr, hlt⟩
      exact ⟨hr, by omega⟩
  have hhist : ∀ (t : ℕ) (ht : t ≤ T),
      filterHist (historyOfProfiles σ S t ht) =
        historyOfProfiles σ₀ S₀ (cnt t) ((hcnt_le t).trans (hLlen ▸ hconf_le_T₀)) := by
    intro t
    induction t with
    | zero =>
        intro ht
        have h0 : cnt 0 = 0 := by simp [cnt]
        rw [historyOfProfiles_zero, hfilt_nil]
        conv_rhs => simp only [h0]
        rw [historyOfProfiles_zero]
    | succ t ih =>
        intro ht
        rw [historyOfProfiles_succ, hfilt_app, ih (Nat.le_of_succ_le ht)]
        by_cases hu : HasUniv (S ⟨t, ht⟩)
        · have hcnt_eq := hcnt_succ_notMem t ht hu
          simp only [hu, not_true_eq_false, ↓reduceIte, List.append_nil]
          congr 1
          exact hcnt_eq.symm
        · obtain ⟨hcnt_eq, hj, hget⟩ := hcnt_succ_mem t ht hu
          simp only [hu, not_false_eq_true, ↓reduceIte]
          have hS₀_eq : S₀ ⟨cnt t, lt_of_lt_of_le hj (hLlen ▸ hconf_le_T₀)⟩ = S ⟨t, ht⟩ := by
            simp only [S₀, hj, ↓reduceDIte, hget]
          have hch_eq :
              σ (historyOfProfiles σ S t (Nat.le_of_succ_le ht)) (S ⟨t, ht⟩) =
                σ₀ (historyOfProfiles σ₀ S₀ (cnt t) ((hcnt_le t).trans (hLlen ▸ hconf_le_T₀)))
                  (S₀ ⟨cnt t, lt_of_lt_of_le hj (hLlen ▸ hconf_le_T₀)⟩) := by
            simp only [σ, hu, ↓reduceDIte, hS₀_eq]
            rw [ih (Nat.le_of_succ_le ht)]
          rw [hch_eq, ← hS₀_eq]
          have hsucc :
              historyOfProfiles σ₀ S₀ (cnt t + 1)
                (Nat.succ_le_of_lt (lt_of_lt_of_le hj (hLlen ▸ hconf_le_T₀))) =
              historyOfProfiles σ₀ S₀ (cnt t) ((hcnt_le t).trans (hLlen ▸ hconf_le_T₀)) ++
                [(S₀ ⟨cnt t, lt_of_lt_of_le hj (hLlen ▸ hconf_le_T₀)⟩,
                  σ₀ (historyOfProfiles σ₀ S₀ (cnt t) ((hcnt_le t).trans (hLlen ▸ hconf_le_T₀)))
                    (S₀ ⟨cnt t, lt_of_lt_of_le hj (hLlen ▸ hconf_le_T₀)⟩))] :=
            historyOfProfiles_succ σ₀ S₀ (cnt t) _
          rw [← hsucc]
          congr 1
          exact hcnt_eq.symm
  have hdis_le : dissatisfaction (playOfProfiles σ S) i ≤
      dissatisfaction (playOfProfiles σ₀ S₀) i := by
    rw [← histDissatisfaction_historyOfProfiles σ S i,
      ← histDissatisfaction_historyOfProfiles σ₀ S₀ i]
    have hfilt_eq : histDissatisfaction (historyOfProfiles σ S T le_rfl) i =
        histDissatisfaction (filterHist (historyOfProfiles σ S T le_rfl)) i := by
      have hgen : ∀ (t : ℕ) (ht : t ≤ T),
          histDissatisfaction (historyOfProfiles σ S t ht) i =
            histDissatisfaction (filterHist (historyOfProfiles σ S t ht)) i := by
        intro t
        induction t with
        | zero =>
            intro _
            rw [historyOfProfiles_zero, hfilt_nil]
        | succ t ih =>
            intro ht
            rw [historyOfProfiles_succ, hfilt_app, histDissatisfaction_append,
              histDissatisfaction_append, ih (Nat.le_of_succ_le ht)]
            by_cases hu : HasUniv (S ⟨t, ht⟩)
            · have hsat : σ (historyOfProfiles σ S t (Nat.le_of_succ_le ht)) (S ⟨t, ht⟩) ∈
                  S ⟨t, ht⟩ i := by
                simp only [σ, hu, ↓reduceDIte]
                exact hu.choose_spec i
              simp [hu, hsat]
            · simp [hu]
      exact hgen T le_rfl
    rw [hfilt_eq, hhist T le_rfl]
    have hpref : ∀ (n m : ℕ) (hm : m ≤ T₀) (hn : n ≤ T₀), m ≤ n →
        histDissatisfaction (historyOfProfiles σ₀ S₀ m hm) i ≤
          histDissatisfaction (historyOfProfiles σ₀ S₀ n hn) i := by
      intro n
      induction n with
      | zero =>
          intro m hm _ hmn
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
          subst hm0
          exact le_rfl
      | succ n ihn =>
          intro m hm hn hmn
          by_cases hle : m ≤ n
          · rw [historyOfProfiles_succ, histDissatisfaction_append]
            exact (ihn m hm (Nat.le_of_succ_le hn) hle).trans (Nat.le_add_right _ _)
          · have hmeq : m = n + 1 := by omega
            subst hmeq
            exact le_rfl
    exact hpref T₀ (cnt T) ((hcnt_le T).trans (hLlen ▸ hconf_le_T₀)) le_rfl
      ((hcnt_le T).trans (hLlen ▸ hconf_le_T₀))
  exact (Nat.cast_le.mpr hdis_le).trans (hσ₀ S₀ hS₀_conf i)

end Papers.arxiv_2501_01969
