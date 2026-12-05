module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.QBFHardness
public import CslibFrontier.Computability.Complexity.Classes.Space

import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# PSPACE Upper Bounds and Completeness Theorems

This module establishes the `PSPACE` upper bounds for `MaxGenReach`, `GenReach`, and
`MaxGenReachPromise`, and combines them with `QBFHardness` to obtain the full `PSPACE`-completeness
theorems of the paper:

* **Finite-horizon equivalence**: Eve wins `MaxGenReach(G, k)` from `u` iff she wins the
  `min(k, |F|) · |V|`-step finite-horizon game `WinMaxInSteps`
  (`evWinsMaxGenReach_iff_winMaxInSteps`).
* **Game verifier (`IsGameVerifier.mem_PSPACE`)**: `maxGenReach_mem_PSPACE` and
  `genReach_mem_PSPACE` (Theorems 1 & 9(1)).
* **Savitch / bounded existential quantification (`setOf_exists_mem_PSPACE`)**:
  `maxGenReachPromise_mem_PSPACE` (Theorem 10(2)).
* **Completeness**: `genReach_pspaceComplete` (Theorem 1), `genReachSizeThree_pspaceComplete`,
  `maxGenReach_pspaceComplete` (Theorem 9(1)), `maxGenReachSizeTwo_pspaceComplete`,
  `maxGenReachPromise_pspaceComplete` (Theorem 10(2)), `maxGenReachPromiseSizeThree_pspaceComplete`.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite-Horizon Characterization of `MaxGenReach` -/

/-- The family of target sets of `G` containing vertex `u`. -/
@[expose]
def hitAt (G : GenReachGame) (u : Fin G.numVerts) : Finset (Finset (Fin G.numVerts)) :=
  G.targetFamily.filter fun F => u ∈ F

theorem mem_hitAt {G : GenReachGame} {u : Fin G.numVerts} {F : Finset (Fin G.numVerts)} :
    F ∈ hitAt G u ↔ F ∈ G.targetFamily ∧ u ∈ F := by
  simp [hitAt]

theorem hitAt_subset_targetFamily (G : GenReachGame) (u : Fin G.numVerts) :
    hitAt G u ⊆ G.targetFamily :=
  Finset.filter_subset _ _

theorem hitAt_subset_visitedTargets (G : GenReachGame) (π : ℕ → Fin G.numVerts) (n : ℕ) :
    hitAt G (π n) ⊆ G.visitedTargets π := by
  intro F hF
  simp only [hitAt, Finset.mem_filter] at hF
  exact G.mem_visitedTargets.mpr ⟨hF.1, ⟨n, hF.2⟩⟩

/-- Eve wins `MaxGenReach(G, k)` from `u` starting with already-visited target sets `S`. -/
@[expose]
def EvWinsMaxFromWith (G : GenReachGame) (u : Fin G.numVerts)
    (S : Finset (Finset (Fin G.numVerts))) (k : ℕ) : Prop :=
  ∃ σ : G.EveStrategy, ∀ τ : G.AdamStrategy,
    k ≤ (S ∪ G.visitedTargets (G.play σ τ u)).card

theorem evWinsMaxGenReachFrom_iff_with (G : GenReachGame) (u : Fin G.numVerts) (k : ℕ) :
    G.EvWinsMaxGenReachFrom u k ↔ EvWinsMaxFromWith G u (hitAt G u) k := by
  refine exists_congr fun σ => forall_congr' fun τ => ?_
  have hsub : hitAt G u ⊆ G.visitedTargets (G.play σ τ u) := by
    have h0 : G.play σ τ u 0 = u := G.play_zero σ τ u
    rw [← h0]
    exact hitAt_subset_visitedTargets G _ 0
  rw [Finset.union_eq_right.mpr hsub]

/-- Step-bounded `MaxGenReach` winning predicate `WinMaxInSteps G k t u S`: Eve can force visiting
at least `k` target sets (including `S`) within `t` steps from `u`. -/
@[expose]
def WinMaxInSteps (G : GenReachGame) (k : ℕ) :
    ℕ → Fin G.numVerts → Finset (Finset (Fin G.numVerts)) → Prop
  | 0, _, S => k ≤ S.card
  | t + 1, u, S =>
      if k ≤ S.card then True
      else if G.isEve u = true then
        ∃ v, G.adj u v = true ∧ WinMaxInSteps G k t v (S ∪ hitAt G v)
      else
        ∀ v, G.adj u v = true → WinMaxInSteps G k t v (S ∪ hitAt G v)

theorem winMaxInSteps_zero (G : GenReachGame) (k : ℕ) (u : Fin G.numVerts)
    (S : Finset (Finset (Fin G.numVerts))) :
    WinMaxInSteps G k 0 u S ↔ k ≤ S.card := Iff.rfl

theorem winMaxInSteps_succ (G : GenReachGame) (k t : ℕ) (u : Fin G.numVerts)
    (S : Finset (Finset (Fin G.numVerts))) :
    WinMaxInSteps G k (t + 1) u S ↔
      if k ≤ S.card then True
      else if G.isEve u = true then
        ∃ v, G.adj u v = true ∧ WinMaxInSteps G k t v (S ∪ hitAt G v)
      else ∀ v, G.adj u v = true → WinMaxInSteps G k t v (S ∪ hitAt G v) := Iff.rfl

theorem winMaxInSteps_of_le_card {G : GenReachGame} {k t : ℕ} {u : Fin G.numVerts}
    {S : Finset (Finset (Fin G.numVerts))} (hk : k ≤ S.card) :
    WinMaxInSteps G k t u S := by
  cases t with
  | zero => exact hk
  | succ t => simp [WinMaxInSteps, hk]

theorem winMaxInSteps_mono_steps {G : GenReachGame} {k : ℕ} :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ {u : Fin G.numVerts} {S : Finset (Finset (Fin G.numVerts))},
      WinMaxInSteps G k t₁ u S → WinMaxInSteps G k t₂ u S
  | 0, t₂, _, _, _, h => winMaxInSteps_of_le_card h
  | t₁ + 1, 0, hle, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | t₁ + 1, t₂ + 1, hle, u, S, h => by
    simp only [WinMaxInSteps] at h ⊢
    split_ifs at h ⊢ with hk hev
    · obtain ⟨v, hadj, hv⟩ := h
      exact ⟨v, hadj, winMaxInSteps_mono_steps (Nat.le_of_succ_le_succ hle) hv⟩
    · intro v hadj
      exact winMaxInSteps_mono_steps (Nat.le_of_succ_le_succ hle) (h v hadj)

theorem winMaxInSteps_mono_set {G : GenReachGame} {k : ℕ} :
    ∀ {t : ℕ} {u : Fin G.numVerts} {S₁ S₂ : Finset (Finset (Fin G.numVerts))},
      S₁ ⊆ S₂ → WinMaxInSteps G k t u S₁ → WinMaxInSteps G k t u S₂
  | 0, _, _, _, hsub, h => h.trans (Finset.card_le_card hsub)
  | t + 1, u, S₁, S₂, hsub, h => by
    by_cases hk2 : k ≤ S₂.card
    · exact winMaxInSteps_of_le_card hk2
    · have hk1 : ¬ k ≤ S₁.card := fun h1 => hk2 (h1.trans (Finset.card_le_card hsub))
      simp only [WinMaxInSteps, hk1, hk2, ↓reduceIte] at h ⊢
      split_ifs at h ⊢ with hev
      · obtain ⟨v, hadj, hv⟩ := h
        exact ⟨v, hadj,
          winMaxInSteps_mono_set (Finset.union_subset_union_left hsub) hv⟩
      · intro v hadj
        exact winMaxInSteps_mono_set (Finset.union_subset_union_left hsub) (h v hadj)

/-- Residual Eve strategy after a fixed prefix `pref` of vertices. -/
private def shiftEvePrefix (G : GenReachGame) (σ : G.EveStrategy)
    (pref : List (Fin G.numVerts)) : G.EveStrategy where
  move h w := σ.move (pref ++ h) w
  valid h w hw := σ.valid (pref ++ h) w hw

/-- Residual Adam strategy after a fixed prefix `pref` of vertices. -/
private def shiftAdamPrefix (G : GenReachGame) (τ : G.AdamStrategy)
    (pref : List (Fin G.numVerts)) : G.AdamStrategy where
  move h w := τ.move (pref ++ h) w
  valid h w hw := τ.valid (pref ++ h) w hw

/-- Play suffix identity: shifting both strategies by the prefix of length `m` reproduces the tail
of the play from step `m` onward. -/
private theorem playPrefix_add_eq (G : GenReachGame) (σ : G.EveStrategy) (τ : G.AdamStrategy)
    (u₀ : Fin G.numVerts) (m : ℕ) :
    let pref := (G.playPrefix σ τ u₀ m).1
    let um := G.play σ τ u₀ m
    ∀ n,
      (G.playPrefix σ τ u₀ (m + n)).1 = pref ++
          (G.playPrefix (shiftEvePrefix G σ pref) (shiftAdamPrefix G τ pref) um n).1 ∧
      G.play σ τ u₀ (m + n) =
        G.play (shiftEvePrefix G σ pref) (shiftAdamPrefix G τ pref) um n := by
  intro pref um n
  induction n with
  | zero =>
    simp [GenReachGame.play_zero, GenReachGame.playPrefix_zero, pref, um]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hcur : (G.playPrefix σ τ u₀ (m + n)).2 =
        (G.playPrefix (shiftEvePrefix G σ pref) (shiftAdamPrefix G τ pref) um n).2 := ih2
    constructor
    · rw [Nat.add_succ]
      simp only [GenReachGame.playPrefix_succ, ih1, hcur, List.append_assoc]
    · rw [Nat.add_succ]
      simp only [GenReachGame.play_eq_playPrefix_snd, GenReachGame.playPrefix_succ, ih1, hcur,
        shiftEvePrefix, shiftAdamPrefix]

/-- Backward soundness: winning within `t` steps implies winning the infinite-horizon game. -/
theorem evWinsMaxFromWith_of_winMaxInSteps {G : GenReachGame} {k : ℕ} :
    ∀ {t : ℕ} {u : Fin G.numVerts} {S : Finset (Finset (Fin G.numVerts))},
      WinMaxInSteps G k t u S → EvWinsMaxFromWith G u S k
  | 0, u, S, h => by
    classical
    refine ⟨G.eveStrategyOfPositional (fun v => (G.deadlockFree v).choose)
      (fun v _ => (G.deadlockFree v).choose_spec), fun τ => ?_⟩
    exact h.trans (Finset.card_le_card Finset.subset_union_left)
  | t + 1, u, S, h => by
    classical
    by_cases hk : k ≤ S.card
    · refine ⟨G.eveStrategyOfPositional (fun v => (G.deadlockFree v).choose)
        (fun v _ => (G.deadlockFree v).choose_spec), fun τ => ?_⟩
      exact hk.trans (Finset.card_le_card Finset.subset_union_left)
    · simp only [WinMaxInSteps, hk, ↓reduceIte] at h
      by_cases hev : G.isEve u = true
      · simp only [hev, ↓reduceIte] at h
        obtain ⟨v, hadj, hv⟩ := h
        obtain ⟨σv, hσv⟩ := evWinsMaxFromWith_of_winMaxInSteps hv
        let σ : G.EveStrategy :=
          { move := fun hist w =>
              match hist with
              | [] => if hwu : w = u then v else (G.deadlockFree w).choose
              | _ :: h' => σv.move h' w
            valid := fun hist w hw => by
              cases hist with
              | nil =>
                dsimp only
                split_ifs with hwu
                · subst hwu; exact hadj
                · exact (G.deadlockFree w).choose_spec
              | cons _ h' => exact σv.valid h' w hw }
        refine ⟨σ, fun τ => ?_⟩
        have hstep1 : (G.playPrefix σ τ u 1).1 = [u] ∧ G.play σ τ u 1 = v := by
          simp [GenReachGame.play_eq_playPrefix_snd, GenReachGame.playPrefix_succ,
            GenReachGame.playPrefix_zero, σ, hev]
        have hshift_eq : shiftEvePrefix G σ [u] = σv := by
          cases σv; rfl
        have htail : ∀ n, G.play σ τ u (1 + n) = G.play σv (shiftAdamPrefix G τ [u]) v n := by
          intro n
          have hadd := (playPrefix_add_eq G σ τ u 1 n).2
          simpa only [hstep1.1, hstep1.2, hshift_eq] using hadd
        have hsub : S ∪ hitAt G v ∪ G.visitedTargets (G.play σv (shiftAdamPrefix G τ [u]) v) ⊆
            S ∪ G.visitedTargets (G.play σ τ u) := by
          intro F hF
          simp only [Finset.mem_union] at hF ⊢
          rcases hF with (hFS | hFv) | hFvis
          · exact Or.inl hFS
          · right
            have h0 : G.play σ τ u 1 = v := hstep1.2
            rw [← h0] at hFv
            exact hitAt_subset_visitedTargets G _ 1 hFv
          · right
            obtain ⟨hFm, ⟨n, hn⟩⟩ := G.mem_visitedTargets.mp hFvis
            exact G.mem_visitedTargets.mpr ⟨hFm, ⟨1 + n, by rw [htail n]; exact hn⟩⟩
        exact (hσv (shiftAdamPrefix G τ [u])).trans (Finset.card_le_card hsub)
      · have had : G.isEve u = false := Bool.eq_false_iff.mpr hev
        simp only [had, Bool.false_eq_true, ↓reduceIte] at h
        have hstrat : ∀ v : Fin G.numVerts, G.adj u v = true →
            ∃ σv : G.EveStrategy, ∀ τ : G.AdamStrategy,
              k ≤ ((S ∪ hitAt G v) ∪ G.visitedTargets (G.play σv τ v)).card :=
          fun v hadj => evWinsMaxFromWith_of_winMaxInSteps (h v hadj)
        let σOf (v : Fin G.numVerts) : G.EveStrategy :=
          if hadj : G.adj u v = true then (hstrat v hadj).choose
          else G.eveStrategyOfPositional (fun w => (G.deadlockFree w).choose)
            (fun w _ => (G.deadlockFree w).choose_spec)
        let σ : G.EveStrategy :=
          { move := fun hist w =>
              match hist with
              | [] => (G.deadlockFree w).choose
              | _ :: h' => (σOf (h'.headD w)).move h' w
            valid := fun hist w hw => by
              cases hist with
              | nil => exact (G.deadlockFree w).choose_spec
              | cons _ h' => exact (σOf (h'.headD w)).valid h' w hw }
        refine ⟨σ, fun τ => ?_⟩
        set v := τ.move [] u
        have hadj_v : G.adj u v = true := τ.valid [] u had
        have hstep1 : (G.playPrefix σ τ u 1).1 = [u] ∧ G.play σ τ u 1 = v := by
          simp [GenReachGame.play_eq_playPrefix_snd, GenReachGame.playPrefix_succ,
            GenReachGame.playPrefix_zero, had, v]
        -- By induction on `n`, the play from step 1 follows `σOf v` and `shiftAdamPrefix G τ [u]`
        have htail_both : ∀ n,
            (G.playPrefix σ τ u (1 + n)).1 =
              u :: (G.playPrefix (σOf v) (shiftAdamPrefix G τ [u]) v n).1 ∧
            G.play σ τ u (1 + n) = G.play (σOf v) (shiftAdamPrefix G τ [u]) v n := by
          intro n
          induction n with
          | zero =>
            simp [GenReachGame.playPrefix_zero, hstep1.1, hstep1.2]
          | succ n ih =>
            obtain ⟨ih1, ih2⟩ := ih
            have hcur : (G.playPrefix σ τ u (1 + n)).2 =
                (G.playPrefix (σOf v) (shiftAdamPrefix G τ [u]) v n).2 := ih2
            have hhead : (G.playPrefix (σOf v) (shiftAdamPrefix G τ [u]) v n).1.headD
                (G.playPrefix (σOf v) (shiftAdamPrefix G τ [u]) v n).2 = v := by
              cases n with
              | zero => simp [GenReachGame.playPrefix_zero]
              | succ m =>
                have hlen' : 0 < m + 1 := Nat.succ_pos m
                have hlen : 0 < (G.playPrefix (σOf v) (shiftAdamPrefix G τ [u]) v (m + 1)).1.length
                    := by
                  rw [G.playPrefix_fst_length]; exact hlen'
                rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
                  List.getElem?_eq_getElem hlen, Option.getD_some,
                  G.playPrefix_fst_getElem _ _ _ (m + 1) 0 hlen', G.play_zero]
            constructor
            · rw [Nat.add_succ]
              simp only [GenReachGame.playPrefix_succ, ih1, hcur, List.cons_append]
            · rw [Nat.add_succ]
              simp only [GenReachGame.play_eq_playPrefix_snd, GenReachGame.playPrefix_succ, ih1,
                hcur, σ, hhead]
              simp only [shiftAdamPrefix, List.singleton_append]
        have hσv_win : k ≤ ((S ∪ hitAt G v) ∪
            G.visitedTargets (G.play (σOf v) (shiftAdamPrefix G τ [u]) v)).card := by
          simp only [σOf, hadj_v, ↓reduceDIte]
          exact (hstrat v hadj_v).choose_spec (shiftAdamPrefix G τ [u])
        have hsub : S ∪ hitAt G v ∪
            G.visitedTargets (G.play (σOf v) (shiftAdamPrefix G τ [u]) v) ⊆
            S ∪ G.visitedTargets (G.play σ τ u) := by
          intro F hF
          simp only [Finset.mem_union] at hF ⊢
          rcases hF with (hFS | hFv) | hFvis
          · exact Or.inl hFS
          · right
            have h0 : G.play σ τ u 1 = v := hstep1.2
            rw [← h0] at hFv
            exact hitAt_subset_visitedTargets G _ 1 hFv
          · right
            obtain ⟨hFm, ⟨n, hn⟩⟩ := G.mem_visitedTargets.mp hFvis
            exact G.mem_visitedTargets.mpr ⟨hFm, ⟨1 + n, by rw [(htail_both n).2]; exact hn⟩⟩
        exact hσv_win.trans (Finset.card_le_card hsub)

/-- Forward completeness: if Eve wins `MaxGenReach(G, k)` from `(u, S)` (with `hitAt G u ⊆ S`),
she wins within `(k - S.card) * G.numVerts` steps. -/
theorem winMaxInSteps_of_evWinsMaxFromWith (G : GenReachGame) (k : ℕ) :
    ∀ (r : ℕ) (u : Fin G.numVerts) (S : Finset (Finset (Fin G.numVerts))),
      k - S.card ≤ r → hitAt G u ⊆ S → EvWinsMaxFromWith G u S k →
      WinMaxInSteps G k (r * G.numVerts) u S := by
  intro r
  induction r with
  | zero =>
    intro u S hr _ _
    exact winMaxInSteps_of_le_card (by omega)
  | succ r ih =>
    intro u S hr hhit hwin
    classical
    by_cases hk : k ≤ S.card
    · exact winMaxInSteps_of_le_card hk
    · -- `T`: vertices hitting a new target set from which Eve still wins
      let T : Finset (Fin G.numVerts) := Finset.univ.filter fun v =>
        ¬ (hitAt G v ⊆ S) ∧ EvWinsMaxFromWith G v (S ∪ hitAt G v) k
      -- Step 1: every `v ∈ T` wins in `r * G.numVerts` steps from `S ∪ hitAt G v`
      have hT_win : ∀ v ∈ T, WinMaxInSteps G k (r * G.numVerts) v (S ∪ hitAt G v) := by
        intro v hv
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨F, hFv, hFnotS⟩ := Finset.not_subset.mp hv.1
        have hlt : S.card < (S ∪ hitAt G v).card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr
            ⟨F, Finset.mem_union_right _ hFv, hFnotS⟩)
        exact ih v (S ∪ hitAt G v) (by omega) Finset.subset_union_right hv.2
      -- Step 2: `u ∈ G.attr T`
      have hu_attr : u ∈ G.attr T := by
        by_contra hu_not
        obtain ⟨σ, hσ⟩ := hwin
        -- For any prefix `pref` and vertex `w` hitting a new target outside `T`, Eve's residual
        -- strategy loses against some Adam counter-strategy `τCounter pref w`
        have hcounter : ∀ (pref : List (Fin G.numVerts)) (w : Fin G.numVerts),
            ¬ (hitAt G w ⊆ S) → w ∉ T →
            ∃ τw : G.AdamStrategy,
              ((S ∪ hitAt G w) ∪
                G.visitedTargets (G.play (shiftEvePrefix G σ pref) τw w)).card < k := by
          intro pref w hnew hwT
          have hnotWin : ¬ EvWinsMaxFromWith G w (S ∪ hitAt G w) k := by
            intro hW
            exact hwT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew, hW⟩)
          have h1 := not_exists.mp hnotWin (shiftEvePrefix G σ pref)
          obtain ⟨τw, hτw⟩ := Classical.not_forall.mp h1
          exact ⟨τw, Nat.lt_of_not_ge hτw⟩
        -- Combined Adam strategy `τ`: follow `attrAdamSafetyStrategy T` until the first new-target
        -- vertex `w` appears, then switch to `τCounter`
        let isNew (v : Fin G.numVerts) : Bool := !decide (hitAt G v ⊆ S)
        let firstNewIdx (l : List (Fin G.numVerts)) : Option ℕ := l.findIdx? isNew
        let τSafe := G.attrAdamSafetyStrategy T
        let τ : G.AdamStrategy :=
          { move := fun hist v =>
              match firstNewIdx (hist ++ [v]) with
              | none => τSafe.move hist v
              | some m =>
                if hm : m < (hist ++ [v]).length then
                  let w := (hist ++ [v])[m]'hm
                  if hcond : ¬ (hitAt G w ⊆ S) ∧ w ∉ T then
                    ((hcounter (hist.take m) w hcond.1 hcond.2).choose).move (hist.drop m) v
                  else τSafe.move hist v
                else τSafe.move hist v
            valid := fun hist v hv => by
              dsimp only
              split
              · exact τSafe.valid hist v hv
              · rename_i m _
                split_ifs with hm hcond
                · exact ((hcounter (hist.take m) ((hist ++ [v])[m]'hm)
                    hcond.1 hcond.2).choose).valid (hist.drop m) v hv
                · exact τSafe.valid hist v hv
                · exact τSafe.valid hist v hv }
        -- Case split on whether the play `π := G.play σ τ u` ever visits a new-target vertex
        set π := G.play σ τ u
        by_cases hex : ∃ n, ¬ (hitAt G (π n) ⊆ S)
        · -- Let `m` be the FIRST step visiting a new-target vertex `w = π m`
          let m := Nat.find hex
          have hm_new : ¬ (hitAt G (π m) ⊆ S) := Nat.find_spec hex
          have hm_min : ∀ j < m, hitAt G (π j) ⊆ S := fun j hj =>
            Classical.not_not.mp (Nat.find_min hex hj)
          -- Up to step `m`, `τ` never triggered a switch, so `π j ∉ G.attr T` for all `j ≤ m`
          have hnot_attr : ∀ j ≤ m, π j ∉ G.attr T := by
            intro j
            induction j with
            | zero => intro _; rw [show π 0 = u from G.play_zero σ τ u]; exact hu_not
            | succ j ihj =>
              intro hj1
              have hnot_j : π j ∉ G.attr T := ihj (by omega)
              have hstep : π (j + 1) =
                  if G.isEve (π j) then σ.move (G.playPrefix σ τ u j).1 (π j)
                  else τ.move (G.playPrefix σ τ u j).1 (π j) := rfl
              rw [hstep]
              cases hevj : G.isEve (π j)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnone : firstNewIdx ((G.playPrefix σ τ u j).1 ++ [π j]) = none := by
                  simp only [firstNewIdx, List.findIdx?_eq_none_iff]
                  intro x hx
                  simp only [isNew, Bool.not_eq_false', decide_eq_true_eq]
                  rcases List.mem_append.mp hx with hx1 | hx2
                  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx1
                    rw [G.playPrefix_fst_length] at ht
                    rw [G.playPrefix_fst_getElem _ _ _ _ t ht]
                    exact hm_min t (by omega)
                  · obtain rfl := List.mem_singleton.mp hx2
                    exact hm_min j (by omega)
                have hmv : τ.move (G.playPrefix σ τ u j).1 (π j) =
                    τSafe.move (G.playPrefix σ τ u j).1 (π j) := by
                  simp only [τ, hnone]
                rw [hmv]
                exact G.attrAdamSafetyStrategy_notMem_attr hnot_j hevj
              · simp only [↓reduceIte]
                exact G.notMem_attr_of_isEve_edge hnot_j hevj
                  (σ.valid (G.playPrefix σ τ u j).1 (π j) hevj)
          have hw_notT : π m ∉ T := fun hT => hnot_attr m le_rfl (G.subset_attr T hT)
          set pref := (G.playPrefix σ τ u m).1
          set w := π m
          let τw := (hcounter pref w hm_new hw_notT).choose
          have hτw_lt : ((S ∪ hitAt G w) ∪
              G.visitedTargets (G.play (shiftEvePrefix G σ pref) τw w)).card < k :=
            (hcounter pref w hm_new hw_notT).choose_spec
          -- From step `m` onward, `τ` agrees with `τw` on the shifted history
          have htail : ∀ n,
              (G.playPrefix σ τ u (m + n)).1 =
                pref ++ (G.playPrefix (shiftEvePrefix G σ pref) τw w n).1 ∧
              π (m + n) = G.play (shiftEvePrefix G σ pref) τw w n := by
            intro n
            induction n with
            | zero =>
              simp [GenReachGame.play_zero, GenReachGame.playPrefix_zero, pref, w, π]
            | succ n ihn =>
              obtain ⟨ih1, ih2⟩ := ihn
              have hlen_pref : pref.length = m := G.playPrefix_fst_length σ τ u m
              have hcur : (G.playPrefix σ τ u (m + n)).2 =
                  (G.playPrefix (shiftEvePrefix G σ pref) τw w n).2 := ih2
              have hlen_app : m < ((G.playPrefix σ τ u (m + n)).1 ++ [π (m + n)]).length := by
                rw [List.length_append, G.playPrefix_fst_length]; simp
              have hget_m :
                  ((G.playPrefix σ τ u (m + n)).1 ++ [π (m + n)])[m]'hlen_app = w := by
                cases n with
                | zero =>
                  rw [List.getElem_append_right (by rw [G.playPrefix_fst_length]; omega)]
                  simp [G.playPrefix_fst_length, w]
                | succ n' =>
                  rw [List.getElem_append_left (by rw [G.playPrefix_fst_length]; omega),
                    G.playPrefix_fst_getElem _ _ _ _ m (by omega)]
              have hfind :
                  firstNewIdx ((G.playPrefix σ τ u (m + n)).1 ++ [π (m + n)]) = some m := by
                simp only [firstNewIdx, List.findIdx?_eq_some_iff_getElem]
                refine ⟨hlen_app, ?_, ?_⟩
                · rw [hget_m]; simp [isNew, hm_new]
                · intro j hj
                  have hget_j : ((G.playPrefix σ τ u (m + n)).1 ++ [π (m + n)])[j]'(by omega) =
                      π j := by
                    rw [List.getElem_append_left (by rw [G.playPrefix_fst_length]; omega),
                      G.playPrefix_fst_getElem _ _ _ _ j (by omega)]
                  rw [hget_j]; simp [isNew, hm_min j hj]
              have htake : (G.playPrefix σ τ u (m + n)).1.take m = pref := by
                rw [ih1, List.take_append_of_le_length hlen_pref.ge,
                  List.take_of_length_le hlen_pref.le]
              have hdrop : (G.playPrefix σ τ u (m + n)).1.drop m =
                  (G.playPrefix (shiftEvePrefix G σ pref) τw w n).1 := by
                rw [ih1, List.drop_append_of_le_length hlen_pref.ge, ← hlen_pref,
                  List.drop_length, List.nil_append]
              constructor
              · rw [Nat.add_succ]
                simp only [GenReachGame.playPrefix_succ, ih1, hcur, List.append_assoc]
              · rw [Nat.add_succ]
                simp only [π, GenReachGame.play_eq_playPrefix_snd, GenReachGame.playPrefix_succ]
                rw [hcur]
                cases hev_cur : G.isEve (G.playPrefix (shiftEvePrefix G σ pref) τw w n).2
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [← hcur]
                  have hτ_eq : ∀ (hist : List (Fin G.numVerts)) (x : Fin G.numVerts)
                      (hf : firstNewIdx (hist ++ [x]) = some m)
                      (hl : m < (hist ++ [x]).length)
                      (hg : (hist ++ [x])[m]'hl = w)
                      (ht : hist.take m = pref),
                      τ.move hist x = τw.move (hist.drop m) x := by
                    intro hist x hf hl hg ht
                    dsimp only [τ]
                    rw [hf]
                    simp only [hl, ↓reduceDIte, hg, ht, hm_new, hw_notT, and_self,
                      not_false_eq_true]
                    rfl
                  change τ.move (G.playPrefix σ τ u (m + n)).1 (π (m + n)) = _
                  rw [hτ_eq _ _ hfind hlen_app hget_m htake, hdrop]
                  rfl
                · simp only [↓reduceIte, ih1]
                  rfl
          -- Every target set visited by `π` belongs to `S ∪ hitAt G w ∪ visitedTargets (tail)`
          have hsub : S ∪ G.visitedTargets π ⊆
              (S ∪ hitAt G w) ∪ G.visitedTargets (G.play (shiftEvePrefix G σ pref) τw w) := by
            intro F hF
            rcases Finset.mem_union.mp hF with hFS | hFvis
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hFS)
            · obtain ⟨hFm, ⟨step, hstep⟩⟩ := G.mem_visitedTargets.mp hFvis
              by_cases hsm : step < m
              · have hhit_s : F ∈ hitAt G (π step) := Finset.mem_filter.mpr ⟨hFm, hstep⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (hm_min step hsm hhit_s))
              · have hstep_eq : step = m + (step - m) := by omega
                rw [hstep_eq, (htail (step - m)).2] at hstep
                exact Finset.mem_union_right _
                  (G.mem_visitedTargets.mpr ⟨hFm, ⟨step - m, hstep⟩⟩)
          have hge : k ≤ (S ∪ G.visitedTargets π).card := hσ τ
          have hle := Finset.card_le_card hsub
          omega
        · -- Never hits any new target set, contradicting `k ≤ card`
          have hsub : S ∪ G.visitedTargets π ⊆ S := by
            intro F hF
            rcases Finset.mem_union.mp hF with hFS | hFvis
            · exact hFS
            · obtain ⟨hFm, ⟨step, hstep⟩⟩ := G.mem_visitedTargets.mp hFvis
              have hall : hitAt G (π step) ⊆ S :=
                Classical.not_not.mp (not_exists.mp hex step)
              exact hall (Finset.mem_filter.mpr ⟨hFm, hstep⟩)
          have hge : k ≤ (S ∪ G.visitedTargets π).card := hσ τ
          have hle := Finset.card_le_card hsub
          omega
      -- Step 3: attractor induction gives `WinMaxInSteps G k (d + r * |V|) v (S ∪ hitAt G v)`
      have hattr_win : ∀ d (v : Fin G.numVerts), v ∈ G.attrIter T d →
          WinMaxInSteps G k (d + r * G.numVerts) v (S ∪ hitAt G v) := by
        intro d
        induction d with
        | zero =>
          intro v hv
          simpa using hT_win v hv
        | succ d ihd =>
          intro v hv
          rw [GenReachGame.attrIter_succ, GenReachGame.mem_attrStep] at hv
          rcases hv with hv_prev | ⟨hev, w, hadj, hw⟩ | ⟨had, hall⟩
          · exact winMaxInSteps_mono_steps (by omega) (ihd v hv_prev)
          · by_cases hkv : k ≤ (S ∪ hitAt G v).card
            · exact winMaxInSteps_of_le_card hkv
            · rw [Nat.succ_add]
              simp only [WinMaxInSteps, hkv, hev, ↓reduceIte]
              exact ⟨w, hadj,
                winMaxInSteps_mono_set (Finset.union_subset_union_left Finset.subset_union_left)
                  (ihd w hw)⟩
          · by_cases hkv : k ≤ (S ∪ hitAt G v).card
            · exact winMaxInSteps_of_le_card hkv
            · rw [Nat.succ_add]
              simp only [WinMaxInSteps, hkv, had, Bool.false_eq_true, ↓reduceIte]
              exact fun w hadj =>
                winMaxInSteps_mono_set (Finset.union_subset_union_left Finset.subset_union_left)
                  (ihd w (hall w hadj))
      have hfin := hattr_win G.numVerts u hu_attr
      rw [Finset.union_eq_left.mpr hhit, show G.numVerts + r * G.numVerts =
        (r + 1) * G.numVerts by ring] at hfin
      exact hfin

/-- **Finite-horizon equivalence**: when `k ≤ G.numTargets`, Eve wins `MaxGenReach(G, k)` iff she
wins the `(G.numTargets * G.numVerts)`-step finite-horizon game `WinMaxInSteps`. -/
theorem evWinsMaxGenReach_iff_winMaxInSteps (G : GenReachGame) {k : ℕ}
    (hk : k ≤ G.numTargets) :
    G.EvWinsMaxGenReach k ↔
      WinMaxInSteps G k (G.numTargets * G.numVerts) G.start (hitAt G G.start) := by
  rw [GenReachGame.evWinsMaxGenReach_iff, evWinsMaxGenReachFrom_iff_with]
  constructor
  · intro h
    exact winMaxInSteps_of_evWinsMaxFromWith G k G.numTargets G.start (hitAt G G.start)
      (by omega) Finset.Subset.rfl h
  · exact evWinsMaxFromWith_of_winMaxInSteps

/-! ### Executable Game Verifier & `MaxGenReach ∈ PSPACE` -/

/-- Replay state for the `MaxGenReach` alternating game verifier:
`(outcome, currentVertex, visitedTargetRowBits)`. -/
private abbrev MaxGRState : Type := Option Bool × ℕ × List Bool

/-- Encoding of `MaxGRState` as framed `(Option Bool, (unary vertex, visited-row bitvector))`. -/
private abbrev encMaxGRState : MaxGRState ↪ List Bool :=
  encPair (encOption encBool) (encPair encUnary encBits)

/-- Initial visited-target bitvector at vertex `u`: bit `i` is `true` iff `u ∈ F_i`. -/
@[expose]
def hitBits (G : GenReachGame) (u : ℕ) : List Bool :=
  (List.range G.numTargets).map fun i => (targetRow G i).getD u false

/-- Update visited-target bitvector `vis` upon entering vertex `v`. -/
@[expose]
def updateVisBits (G : GenReachGame) (vis : List Bool) (v : ℕ) : List Bool :=
  (List.range G.numTargets).map fun i => vis.getD i false || (targetRow G i).getD v false

theorem length_updateVisBits (G : GenReachGame) (vis : List Bool) (v : ℕ) :
    (updateVisBits G vis v).length = G.numTargets := by
  simp [updateVisBits]

/-- Count of distinct visited target sets recorded in `vis` (`distinctTargetIndices`). -/
@[expose]
def countDistinctVis (G : GenReachGame) (vis : List Bool) : ℕ :=
  (distinctTargetIndices G).countP fun i => vis.getD i false

/-- Bitvector `vis` faithfully represents a target subfamily `S ⊆ G.targetFamily`. -/
def VisRepresents (G : GenReachGame) (vis : List Bool)
    (S : Finset (Finset (Fin G.numVerts))) : Prop :=
  S ⊆ G.targetFamily ∧
    ∀ i : Fin G.numTargets, vis.getD i.val false = decide (G.targetSet i ∈ S)

theorem visRepresents_hitAt (G : GenReachGame) (u : Fin G.numVerts) :
    VisRepresents G (hitBits G u.val) (hitAt G u) := by
  refine ⟨hitAt_subset_targetFamily G u, fun i => ?_⟩
  rw [hitBits, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
    getD_targetRow G i u]
  rw [Bool.eq_iff_iff]
  simp [hitAt, GenReachGame.mem_targetSet, G.mem_targetFamily.mpr ⟨i, rfl⟩]

theorem visRepresents_update {G : GenReachGame} {vis : List Bool}
    {S : Finset (Finset (Fin G.numVerts))} (hrep : VisRepresents G vis S) (v : Fin G.numVerts) :
    VisRepresents G (updateVisBits G vis v.val) (S ∪ hitAt G v) := by
  refine ⟨Finset.union_subset hrep.1 (hitAt_subset_targetFamily G v), fun i => ?_⟩
  rw [updateVisBits, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
    List.getElem_range, hrep.2 i, getD_targetRow G i v]
  rw [Bool.eq_iff_iff]
  simp [hitAt, GenReachGame.mem_targetSet, G.mem_targetFamily.mpr ⟨i, rfl⟩]

theorem countDistinctVis_eq_card {G : GenReachGame} {vis : List Bool}
    {S : Finset (Finset (Fin G.numVerts))} (hrep : VisRepresents G vis S) :
    countDistinctVis G vis = S.card := by
  classical
  have hsub : ∀ i ∈ distinctTargetIndices G, i < G.numTargets := fun i hi =>
    (mem_distinctTargetIndices_iff.mp hi).1
  let filt := (distinctTargetIndices G).filter fun i => vis.getD i false
  have hnd : filt.Nodup := (nodup_distinctTargetIndices G).filter _
  rw [countDistinctVis, List.countP_eq_length_filter]
  change filt.length = S.card
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun i hi => G.targetSet ⟨i, hsub i (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    (fun i hi => ?_)
    (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    (fun F hF => ?_)
  · obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hr := hrep.2 ⟨i, hsub i hm1⟩
    dsimp only at hr
    rw [hm2] at hr
    exact decide_eq_true_iff.mp hr.symm
  · have h1 := (mem_distinctTargetIndices_iff.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hi₁)).1).2
    have h2 := (mem_distinctTargetIndices_iff.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hi₂)).1).2
    have hrow : targetRow G i₁ = targetRow G i₂ := (targetRow_eq_iff G _ _).mpr heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 i₁ hlt hrow
    · exact h1 i₂ hgt hrow.symm
  · obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp (hrep.1 hF)
    have hex : ∃ j < G.numTargets, targetRow G j = targetRow G i₀.val :=
      ⟨i₀.val, i₀.isLt, rfl⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    have hmin : ∀ m < j, targetRow G m ≠ targetRow G i₀.val := fun m hm heq =>
      Nat.find_min hex hm ⟨hm.trans hj.1, heq⟩
    have hset : G.targetSet ⟨j, hj.1⟩ = G.targetSet i₀ :=
      (targetRow_eq_iff G ⟨j, hj.1⟩ i₀).mp hj.2
    refine ⟨j, ?_, hset⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_distinctTargetIndices_iff.mpr
      ⟨hj.1, fun m hm heq => hmin m hm (heq.trans hj.2)⟩, ?_⟩
    rw [hrep.2 ⟨j, hj.1⟩, hset]
    exact decide_eq_true hF

/-- One step transition in the `MaxGenReach` game verifier given the mover's `G.numVerts` bits. -/
private def maxGRNext (G : GenReachGame) (k : ℕ) (u : ℕ) (vis : List Bool)
    (bits : List Bool) : MaxGRState :=
  let v := GeneralizedGeography.choice bits
  if decide (v < G.numVerts) && adjAt G u v then
    let vis' := updateVisBits G vis v
    if decide (k ≤ countDistinctVis G vis') then (some true, v, vis')
    else (none, v, vis')
  else
    (some (!isEveAt G u), u, vis)

/-- Process one block of `2 * G.numVerts` alternating single-bit moves. -/
private def maxGRStep (G : GenReachGame) (k : ℕ) (st : MaxGRState)
    (block : List Bool) : MaxGRState :=
  if st.1.isSome then st
  else maxGRNext G k st.2.1 st.2.2
    (GeneralizedGeography.moverBits G.numVerts (isEveAt G st.2.1) block)

/-- Initial replay state for `(G, k)`. -/
private def maxGRInit (G : GenReachGame) (k : ℕ) : MaxGRState :=
  let vis₀ := hitBits G G.start.val
  if decide (k ≤ countDistinctVis G vis₀) then (some true, G.start.val, vis₀)
  else (none, G.start.val, vis₀)

/-- Alternating-game verifier for `MaxGenReach`. -/
private def maxGRVerifier (x : MaxGenReachInstance × List Bool) : Bool :=
  let G := x.1.game
  let k := x.1.threshold
  if decide (k ≤ G.numTargets) then
    ((GeneralizedGeography.blocks G.numVerts (G.numTargets * G.numVerts) x.2).foldl
      (maxGRStep G k) (maxGRInit G k)).1.getD false
  else false

private theorem foldl_maxGRStep_some (G : GenReachGame) (k : ℕ) (b : Bool) (rest : ℕ × List Bool) :
    ∀ bs : List (List Bool), bs.foldl (maxGRStep G k) (some b, rest) = (some b, rest)
  | [] => rfl
  | _ :: bs => by
    rw [List.foldl_cons]
    simp only [maxGRStep, Option.isSome_some, ↓reduceIte]
    exact foldl_maxGRStep_some G k b rest bs

private theorem blocks_succ_eq (B R : ℕ) (z : List Bool) :
    GeneralizedGeography.blocks B (R + 1) z =
      z.take (2 * B) :: GeneralizedGeography.blocks B R (z.drop (2 * B)) := by
  simp only [GeneralizedGeography.blocks, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, List.drop_zero]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

private theorem blocks_take_eq (B R : ℕ) (z : List Bool) :
    GeneralizedGeography.blocks B R (z.take (2 * B * R)) = GeneralizedGeography.blocks B R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 2 * B * r + 2 * B ≤ 2 * B * R := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  omega

private theorem moverBits_take_eq (B : ℕ) (first : Bool) (z : List Bool) :
    GeneralizedGeography.moverBits B first (z.take (2 * B)) =
      GeneralizedGeography.moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

private theorem exists_choice_legal_iff {G : GenReachGame} {u : Fin G.numVerts}
    {P : Fin G.numVerts → Prop} :
    (∃ x : List Bool, x.length = G.numVerts ∧
      ∃ hlt : GeneralizedGeography.choice x < G.numVerts,
        G.adj u ⟨GeneralizedGeography.choice x, hlt⟩ = true ∧
          P ⟨GeneralizedGeography.choice x, hlt⟩) ↔
      ∃ v : Fin G.numVerts, G.adj u v = true ∧ P v := by
  constructor
  · rintro ⟨x, -, hlt, hadj, hP⟩
    exact ⟨⟨GeneralizedGeography.choice x, hlt⟩, hadj, hP⟩
  · rintro ⟨v, hadj, hP⟩
    let ind := List.replicate v.val false ++ true :: List.replicate (G.numVerts - v.val - 1) false
    have hlen : ind.length = G.numVerts := by
      simp only [ind, List.length_append, List.length_replicate, List.length_cons]
      omega
    have hch : GeneralizedGeography.choice ind = v.val := by
      rw [GeneralizedGeography.choice, List.idxOf_append_of_notMem (by simp),
        List.idxOf_cons_self]
      simp
    refine ⟨ind, hlen, by rw [hch]; exact v.isLt, ?_, ?_⟩
    · have : (⟨GeneralizedGeography.choice ind, by rw [hch]; exact v.isLt⟩ : Fin G.numVerts) = v :=
        Fin.ext hch
      rwa [this]
    · have : (⟨GeneralizedGeography.choice ind, by rw [hch]; exact v.isLt⟩ : Fin G.numVerts) = v :=
        Fin.ext hch
      rwa [this]

private theorem forall_choice_legal_iff {G : GenReachGame} {u : Fin G.numVerts}
    {P : Fin G.numVerts → Prop} :
    (∀ y : List Bool, y.length = G.numVerts →
      ∀ hlt : GeneralizedGeography.choice y < G.numVerts,
        G.adj u ⟨GeneralizedGeography.choice y, hlt⟩ = true →
          P ⟨GeneralizedGeography.choice y, hlt⟩) ↔
      ∀ v : Fin G.numVerts, G.adj u v = true → P v := by
  have h := not_iff_not.mpr (exists_choice_legal_iff (G := G) (u := u) (P := fun v => ¬ P v))
  simpa only [not_exists, not_and, Classical.not_not] using h

/-- Alternating single-bit replay of `maxGRStep` matches `WinMaxInSteps` exactly. -/
private theorem alternation_foldl_maxGRStep (G : GenReachGame) (k : ℕ) :
    ∀ (r : ℕ) (u : Fin G.numVerts) (S : Finset (Finset (Fin G.numVerts))) (vis : List Bool),
      VisRepresents G vis S → ¬ k ≤ S.card →
      (Alternation true (List.replicate (2 * G.numVerts * r) 1) (fun z =>
          ((GeneralizedGeography.blocks G.numVerts r z).foldl (maxGRStep G k)
            (none, u.val, vis)).1.getD false = true) ↔
        WinMaxInSteps G k r u S)
  | 0, u, S, vis, _, hnotk => by
    simp [GeneralizedGeography.blocks, WinMaxInSteps, hnotk]
  | r + 1, u, S, vis, hrep, hnotk => by
    have hP (z : List Bool) :
        ((GeneralizedGeography.blocks G.numVerts (r + 1) z).foldl (maxGRStep G k)
            (none, u.val, vis)).1.getD false = true ↔
          ((GeneralizedGeography.blocks G.numVerts r (z.drop (2 * G.numVerts))).foldl
            (maxGRStep G k) (maxGRNext G k u.val vis
              (GeneralizedGeography.moverBits G.numVerts (isEveAt G u.val) z))).1.getD false =
            true := by
      rw [blocks_succ_eq, List.foldl_cons]
      simp only [maxGRStep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, moverBits_take_eq]
    have hlegal (bits : List Bool) (hlt : GeneralizedGeography.choice bits < G.numVerts)
        (hadj : G.adj u ⟨GeneralizedGeography.choice bits, hlt⟩ = true) :
        Alternation true (List.replicate (2 * G.numVerts * r) 1) (fun rest =>
          ((GeneralizedGeography.blocks G.numVerts r rest).foldl (maxGRStep G k)
            (maxGRNext G k u.val vis bits)).1.getD false = true) ↔
          WinMaxInSteps G k r ⟨GeneralizedGeography.choice bits, hlt⟩
            (S ∪ hitAt G ⟨GeneralizedGeography.choice bits, hlt⟩) := by
      let v : Fin G.numVerts := ⟨GeneralizedGeography.choice bits, hlt⟩
      have hcond : (decide (GeneralizedGeography.choice bits < G.numVerts) &&
          adjAt G u.val (GeneralizedGeography.choice bits)) = true := by
        rw [show GeneralizedGeography.choice bits = v.val from rfl, adjAt_eq G u v, hadj,
          decide_eq_true hlt]
        rfl
      have hrep' := visRepresents_update hrep v
      have hcnt : countDistinctVis G (updateVisBits G vis (GeneralizedGeography.choice bits)) =
          (S ∪ hitAt G v).card := countDistinctVis_eq_card hrep'
      by_cases hkv : k ≤ (S ∪ hitAt G v).card
      · have hnext : maxGRNext G k u.val vis bits =
            (some true, v.val, updateVisBits G vis v.val) := by
          dsimp only [maxGRNext]
          simp only [hcond, ↓reduceIte, hcnt, decide_eq_true hkv]; rfl
        simp only [hnext, foldl_maxGRStep_some, Option.getD_some, alternation_const, true_iff]
        exact winMaxInSteps_of_le_card hkv
      · have hnext : maxGRNext G k u.val vis bits =
            (none, v.val, updateVisBits G vis v.val) := by
          dsimp only [maxGRNext]
          simp only [hcond, ↓reduceIte, hcnt, decide_eq_false hkv, Bool.false_eq_true]; rfl
        rw [hnext]
        exact alternation_foldl_maxGRStep G k r v (S ∪ hitAt G v) _ hrep' hkv
    have hillegal (bits : List Bool)
        (hbad : ¬ (decide (GeneralizedGeography.choice bits < G.numVerts) &&
          adjAt G u.val (GeneralizedGeography.choice bits)) = true) :
        Alternation true (List.replicate (2 * G.numVerts * r) 1) (fun rest =>
          ((GeneralizedGeography.blocks G.numVerts r rest).foldl (maxGRStep G k)
            (maxGRNext G k u.val vis bits)).1.getD false = true) ↔
          (!G.isEve u) = true := by
      have hnext : maxGRNext G k u.val vis bits = (some (!G.isEve u), u.val, vis) := by
        dsimp only [maxGRNext]
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, isEveAt_eq G u]
      simp only [hnext, foldl_maxGRStep_some, Option.getD_some, alternation_const]
    rw [show 2 * G.numVerts * (r + 1) = 2 * G.numVerts + 2 * G.numVerts * r by ring,
      List.replicate_add, alternation_congr hP, isEveAt_eq G u]
    cases hev : G.isEve u
    · rw [GeneralizedGeography.alternation_moverBits_false
        (F := fun bits rest => ((GeneralizedGeography.blocks G.numVerts r rest).foldl
          (maxGRStep G k) (maxGRNext G k u.val vis bits)).1.getD false = true)]
      have hy (y : List Bool) :
          Alternation true (List.replicate (2 * G.numVerts * r) 1) (fun rest =>
            ((GeneralizedGeography.blocks G.numVerts r rest).foldl (maxGRStep G k)
              (maxGRNext G k u.val vis y)).1.getD false = true) ↔
            ∀ hlt : GeneralizedGeography.choice y < G.numVerts,
              G.adj u ⟨GeneralizedGeography.choice y, hlt⟩ = true →
                WinMaxInSteps G k r ⟨GeneralizedGeography.choice y, hlt⟩
                  (S ∪ hitAt G ⟨GeneralizedGeography.choice y, hlt⟩) := by
        by_cases hcond : (decide (GeneralizedGeography.choice y < G.numVerts) &&
            adjAt G u.val (GeneralizedGeography.choice y)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlt, hadj⟩ := hcond
          rw [adjAt_eq G u ⟨GeneralizedGeography.choice y, hlt⟩] at hadj
          rw [hlegal y hlt hadj]
          exact ⟨fun h _ _ => h, fun h => h hlt hadj⟩
        · rw [hillegal y hcond, hev]
          simp only [Bool.not_false, true_iff]
          intro hlt hadj
          exfalso; apply hcond
          rw [Bool.and_eq_true, decide_eq_true_eq, adjAt_eq G u ⟨_, hlt⟩]
          exact ⟨hlt, hadj⟩
      simp only [hy, WinMaxInSteps, hnotk, hev, Bool.false_eq_true, ↓reduceIte]
      exact forall_choice_legal_iff (P := fun v => WinMaxInSteps G k r v (S ∪ hitAt G v))
    · rw [GeneralizedGeography.alternation_moverBits_true
        (F := fun bits rest => ((GeneralizedGeography.blocks G.numVerts r rest).foldl
          (maxGRStep G k) (maxGRNext G k u.val vis bits)).1.getD false = true)]
      have hx (x : List Bool) :
          Alternation true (List.replicate (2 * G.numVerts * r) 1) (fun rest =>
            ((GeneralizedGeography.blocks G.numVerts r rest).foldl (maxGRStep G k)
              (maxGRNext G k u.val vis x)).1.getD false = true) ↔
            ∃ hlt : GeneralizedGeography.choice x < G.numVerts,
              G.adj u ⟨GeneralizedGeography.choice x, hlt⟩ = true ∧
                WinMaxInSteps G k r ⟨GeneralizedGeography.choice x, hlt⟩
                  (S ∪ hitAt G ⟨GeneralizedGeography.choice x, hlt⟩) := by
        by_cases hcond : (decide (GeneralizedGeography.choice x < G.numVerts) &&
            adjAt G u.val (GeneralizedGeography.choice x)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlt, hadj⟩ := hcond
          rw [adjAt_eq G u ⟨GeneralizedGeography.choice x, hlt⟩] at hadj
          rw [hlegal x hlt hadj]
          exact ⟨fun h => ⟨hlt, hadj, h⟩, fun ⟨_, _, h⟩ => h⟩
        · rw [hillegal x hcond, hev]
          simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro hlt hadj _
          apply hcond
          rw [Bool.and_eq_true, decide_eq_true_eq, adjAt_eq G u ⟨_, hlt⟩]
          exact ⟨hlt, hadj⟩
      simp only [hx, WinMaxInSteps, hnotk, hev, ↓reduceIte]
      exact exists_choice_legal_iff (P := fun v => WinMaxInSteps G k r v (S ∪ hitAt G v))

/-- `maxGRVerifier` is a game verifier for `MaxGenReach` with move polynomial `X^3`. -/
private theorem isGameVerifier_maxGRVerifier :
    IsGameVerifier encMaxGenReach (Polynomial.X ^ 3) maxGRVerifier MaxGenReach := by
  rintro ⟨G, k⟩
  set n := (encMaxGenReach ⟨G, k⟩).length
  have hG_le : (encGame G).length ≤ n := by
    have := length_le_encPair_left encGame encNat (G, k)
    simpa [n] using this
  have hV_le : G.numVerts ≤ n := G.numVerts_le_length_encode.trans hG_le
  have hT_le : G.numTargets ≤ n := G.numTargets_le_length_encode.trans hG_le
  have hle : 2 * G.numVerts * (G.numTargets * G.numVerts) ≤
      2 * ((Polynomial.X ^ 3 : Polynomial ℕ).eval n) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left 2 ?_
    have h1 : G.numTargets * G.numVerts ≤ n * n := Nat.mul_le_mul hT_le hV_le
    calc G.numVerts * (G.numTargets * G.numVerts)
        ≤ n * (n * n) := Nat.mul_le_mul hV_le h1
      _ = n ^ 3 := by ring
  by_cases hk : k ≤ G.numTargets
  · rw [← Nat.add_sub_cancel' hle, List.replicate_add,
      alternation_append_iff fun z => by
        simp only [sum_replicate_one, maxGRVerifier, decide_eq_true hk, ↓reduceIte, blocks_take_eq]]
    simp only [maxGRVerifier, decide_eq_true hk, ↓reduceIte]
    have hrep0 := visRepresents_hitAt G G.start
    have hcnt0 := countDistinctVis_eq_card hrep0
    rw [show (⟨G, k⟩ : MaxGenReachInstance) ∈ MaxGenReach ↔ G.EvWinsMaxGenReach k from Iff.rfl,
      evWinsMaxGenReach_iff_winMaxInSteps G hk]
    by_cases hk0 : k ≤ (hitAt G G.start).card
    · have hinit : maxGRInit G k = (some true, G.start.val, hitBits G G.start.val) := by
        simp [maxGRInit, hcnt0, hk0]
      simp only [hinit, foldl_maxGRStep_some, Option.getD_some, alternation_const, iff_true]
      exact winMaxInSteps_of_le_card hk0
    · have hinit : maxGRInit G k = (none, G.start.val, hitBits G G.start.val) := by
        simp [maxGRInit, hcnt0, hk0]
      rw [hinit]
      exact (alternation_foldl_maxGRStep G k (G.numTargets * G.numVerts) G.start
        (hitAt G G.start) (hitBits G G.start.val) hrep0 hk0).symm
  · have hfalse : ¬ G.EvWinsMaxGenReach k := by
      rintro ⟨σ, hσ⟩
      let τ : G.AdamStrategy :=
        { move := fun _ u => (G.deadlockFree u).choose
          valid := fun _ u _ => (G.deadlockFree u).choose_spec }
      have hcard := hσ τ
      have hle_tf : (G.visitedTargets (G.play σ τ G.start)).card ≤ G.targetFamily.card :=
        Finset.card_le_card fun F hF => (G.mem_visitedTargets.mp hF).1
      have htf_le : G.targetFamily.card ≤ G.numTargets := by
        calc G.targetFamily.card = (Finset.univ.image G.targetSet).card := rfl
          _ ≤ (Finset.univ : Finset (Fin G.numTargets)).card := Finset.card_image_le
          _ = G.numTargets := Fintype.card_fin _
      omega
    simp only [maxGRVerifier, decide_eq_false hk, Bool.false_eq_true, ↓reduceIte,
      alternation_const, iff_false]
    exact hfalse

/-! ### Polynomial-Time Computability of `maxGRVerifier` -/

private theorem length_encMaxGRState_step_le (G : GenReachGame) (k : ℕ)
    (st : MaxGRState) (block : List Bool) :
    (encMaxGRState (maxGRStep G k st block)).length ≤
      (encMaxGRState st).length + 6 * (encGame G).length + 20 := by
  obtain ⟨o, u, vis⟩ := st
  unfold maxGRStep
  split_ifs with ho
  · omega
  · have ho' : o = none := by cases o <;> simp_all
    subst ho'
    dsimp only [maxGRNext]
    set v := GeneralizedGeography.choice
      (GeneralizedGeography.moverBits G.numVerts (isEveAt G u) block)
    split_ifs with hleg hwin
    · have hlt : v < G.numVerts := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleg
        exact hleg.1
      have hlen_vis : (updateVisBits G vis v).length = G.numTargets := by
        simp [updateVisBits]
      have hV : G.numVerts ≤ (encGame G).length := G.numVerts_le_length_encode
      have hT : G.numTargets ≤ (encGame G).length := G.numTargets_le_length_encode
      enc_len [encMaxGRState]
    · have hlt : v < G.numVerts := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleg
        exact hleg.1
      have hlen_vis : (updateVisBits G vis v).length = G.numTargets := by
        simp [updateVisBits]
      have hV : G.numVerts ≤ (encGame G).length := G.numVerts_le_length_encode
      have hT : G.numTargets ≤ (encGame G).length := G.numTargets_le_length_encode
      enc_len [encMaxGRState]
    · enc_len [encMaxGRState]

@[fun_prop]
theorem computableInPolyTime_hitBits :
    ComputableInPolyTime (fun p : GenReachGame × ℕ => hitBits p.1 p.2)
      (encPair encGame encUnary) encBits := by
  have hG := fst encGame encUnary
  have hu := snd encGame encUnary
  refine mapToBitsWithInput (range.comp (computableInPolyTime_numTargets.comp hG)) ?_
  have h1 := fst (encPair encGame encUnary) encUnary
  have hi := snd (encPair encGame encUnary) encUnary
  exact bitsGetDWithInput
    (computableInPolyTime_targetRow.comp ((hG.comp h1).prod hi)) (hu.comp h1) false

@[fun_prop]
theorem computableInPolyTime_updateVisBits :
    ComputableInPolyTime (fun p : (GenReachGame × List Bool) × ℕ => updateVisBits p.1.1 p.1.2 p.2)
      (encPair (encPair encGame encBits) encUnary) encBits := by
  let encA := encPair (encPair encGame encBits) encUnary
  have hG : ComputableInPolyTime (fun p : (GenReachGame × List Bool) × ℕ => p.1.1) encA encGame :=
    (fst encGame encBits).comp (fst (encPair encGame encBits) encUnary)
  have hvis : ComputableInPolyTime (fun p : (GenReachGame × List Bool) × ℕ => p.1.2) encA encBits :=
    (snd encGame encBits).comp (fst (encPair encGame encBits) encUnary)
  have hv : ComputableInPolyTime (fun p : (GenReachGame × List Bool) × ℕ => p.2) encA encUnary :=
    snd (encPair encGame encBits) encUnary
  refine mapToBitsWithInput (range.comp (computableInPolyTime_numTargets.comp hG)) ?_
  have h1 := fst encA encUnary
  have hi := snd encA encUnary
  exact bool_or.comp
    ((bitsGetDWithInput (hvis.comp h1) hi false).prod
      (bitsGetDWithInput (computableInPolyTime_targetRow.comp ((hG.comp h1).prod hi))
        (hv.comp h1) false))

@[fun_prop]
theorem computableInPolyTime_countDistinctVis :
    ComputableInPolyTime (fun p : GenReachGame × List Bool => countDistinctVis p.1 p.2)
      (encPair encGame encBits) encUnary := by
  refine countPWithInput
    (computableInPolyTime_distinctTargetIndices.comp (fst encGame encBits)) ?_
  exact bitsGetDWithInput ((snd encGame encBits).comp (fst (encPair encGame encBits) encUnary))
    (snd (encPair encGame encBits) encUnary) false

/-- `maxGRVerifier` is computable in polynomial time. -/
private theorem computableInPolyTime_maxGRVerifier :
    ComputableInPolyTime maxGRVerifier (encPair encMaxGenReach encBits) encBool := by
  let encIn := encPair encMaxGenReach encBits
  have hx : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.1)
      encIn encMaxGenReach := fst encMaxGenReach encBits
  have hz : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.2)
      encIn encBits := snd encMaxGenReach encBits
  have hG : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.1.game)
      encIn encGame := computableInPolyTime_maxGenReach_game.comp hx
  have hk : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.1.threshold)
      encIn encNat := computableInPolyTime_maxGenReach_threshold.comp hx
  have hB : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.1.game.numVerts)
      encIn encUnary := computableInPolyTime_numVerts.comp hG
  have hT : ComputableInPolyTime (fun p : MaxGenReachInstance × List Bool => p.1.game.numTargets)
      encIn encUnary := computableInPolyTime_numTargets.comp hG
  have hR : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool => p.1.game.numTargets * p.1.game.numVerts)
      encIn encUnary := unary_mul.comp (hT.prod hB)
  have hblocks : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool =>
        GeneralizedGeography.blocks p.1.game.numVerts (p.1.game.numTargets * p.1.game.numVerts) p.2)
      encIn (encList encBits) := by
    have h2B : ComputableInPolyTime
        (fun q : (MaxGenReachInstance × List Bool) × ℕ => 2 * q.1.1.game.numVerts)
        (encPair encIn encUnary) encUnary :=
      unary_mul.comp ((const 2).prod (hB.comp (fst encIn encUnary)))
    unfold GeneralizedGeography.blocks
    exact mapWithInput (range.comp hR)
      (bitsTakeWithInput
        (bitsDropWithInput (hz.comp (fst encIn encUnary))
          (unary_mul.comp (h2B.prod (snd encIn encUnary))))
        h2B)
  have hinit : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool => maxGRInit p.1.game p.1.threshold)
      encIn encMaxGRState := by
    have hs := computableInPolyTime_startVal.comp hG
    have hvis0 := computableInPolyTime_hitBits.comp (hG.prod hs)
    have hcnt0 := computableInPolyTime_countDistinctVis.comp (hG.prod hvis0)
    have hcond := binary_le' hk (unary_to_binary.comp hcnt0)
    exact ite hcond
      ((const (encOut := encOption encBool) (some true)).prod (hs.prod hvis0))
      ((const (encOut := encOption encBool) (none : Option Bool)).prod (hs.prod hvis0))
  let encStep := encPair (encPair encIn encMaxGRState) encBits
  have hstep : ComputableInPolyTime
      (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool =>
        maxGRStep q.1.1.1.game q.1.1.1.threshold q.1.2 q.2)
      encStep encMaxGRState := by
    have hX : ComputableInPolyTime
        (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool => q.1.1)
        encStep encIn := (fst encIn encMaxGRState).comp (fst (encPair encIn encMaxGRState) encBits)
    have hst : ComputableInPolyTime
        (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool => q.1.2)
        encStep encMaxGRState :=
      (snd encIn encMaxGRState).comp (fst (encPair encIn encMaxGRState) encBits)
    have hblk : ComputableInPolyTime
        (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool => q.2)
        encStep encBits := snd (encPair encIn encMaxGRState) encBits
    have hGs := hG.comp hX
    have hks := hk.comp hX
    have hBs := hB.comp hX
    have ho := (fst (encOption encBool) (encPair encUnary encBits)).comp hst
    have hrest := (snd (encOption encBool) (encPair encUnary encBits)).comp hst
    have hu := (fst encUnary encBits).comp hrest
    have hvis := (snd encUnary encBits).comp hrest
    have hev := computableInPolyTime_isEveAt.comp (hGs.prod hu)
    have hbits : ComputableInPolyTime
        (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool =>
          GeneralizedGeography.moverBits q.1.1.1.game.numVerts (isEveAt q.1.1.1.game q.1.2.2.1) q.2)
        encStep (encList encBool) :=
      GeneralizedGeography.computableInPolyTime_moverBits hBs hev hblk
    have hv : ComputableInPolyTime
        (fun q : ((MaxGenReachInstance × List Bool) × MaxGRState) × List Bool =>
          GeneralizedGeography.choice
            (GeneralizedGeography.moverBits q.1.1.1.game.numVerts
              (isEveAt q.1.1.1.game q.1.2.2.1) q.2))
        encStep encUnary :=
      idxOfWithInput hbits (const true)
    have hleg := bool_and.comp
      ((unary_lt' hv hBs).prod (computableInPolyTime_adjAt.comp ((hGs.prod hu).prod hv)))
    have hvis' := computableInPolyTime_updateVisBits.comp ((hGs.prod hvis).prod hv)
    have hcnt' := computableInPolyTime_countDistinctVis.comp (hGs.prod hvis')
    have hwin := binary_le' hks (unary_to_binary.comp hcnt')
    have hnext_ok := ite hwin
      ((const (encOut := encOption encBool) (some true)).prod (hv.prod hvis'))
      ((const (encOut := encOption encBool) (none : Option Bool)).prod (hv.prod hvis'))
    have hnext_bad := ((optionSome encBool).comp (bool_not.comp hev)).prod (hu.prod hvis)
    have hnext := ite hleg hnext_ok hnext_bad
    exact ite (optionIsSome ho) hst hnext
  have hfold := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun x : MaxGenReachInstance × List Bool => maxGRStep x.1.game x.1.threshold)
    hinit ⟨hblocks, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 6 * (encIn x).length + 20)
    ⟨((PolyBounded.const 6).mul .self).add (.const 20),
      fun x st b _ => (length_encMaxGRState_step_le x.1.game x.1.threshold st b).trans (by
        have h1 := length_le_encPair_left encMaxGenReach encBits x
        have h2 := length_le_encPair_left encGame encNat (x.1.game, x.1.threshold)
        dsimp only at h2
        have h3 : (encMaxGenReach x.1).length =
            (encPair encGame encNat (x.1.game, x.1.threshold)).length := rfl
        have h4 : (encIn x).length = (encPair encMaxGenReach encBits x).length := rfl
        omega)⟩
  have hout := optionGetDWithInput
    ((fst (encOption encBool) (encPair encUnary encBits)).comp hfold) (const false)
  have hguard := binary_le' hk (unary_to_binary.comp hT)
  exact ite hguard hout (const false)

/-- **Theorem 9(1) Upper Bound (`main.tex:729`)**: `MaxGenReach ∈ PSPACE`. -/
theorem maxGenReach_mem_PSPACE : MaxGenReach ∈ PSPACE encMaxGenReach :=
  isGameVerifier_maxGRVerifier.mem_PSPACE computableInPolyTime_maxGRVerifier

/-- **Theorem 1 Upper Bound (`main.tex:195`)**: `GenReach ∈ PSPACE`. -/
theorem genReach_mem_PSPACE : GenReach ∈ PSPACE encGame := by
  have hred : PolyTimeReducible encGame encMaxGenReach GenReach MaxGenReach := by
    refine ⟨fun G => ⟨G, (distinctTargetIndices G).length⟩, ?_, fun G => ?_⟩
    · exact computableInPolyTime_maxGenReach_mk (id' (encIn := encGame))
        (unary_to_binary.comp
          ((length_list encUnary).comp computableInPolyTime_distinctTargetIndices))
    · simp only [mem_GenReach_iff, mem_MaxGenReach_iff, distinctTargetIndices_length_eq_card]
      exact G.evWinsGenReach_iff_maxGenReach_card
  exact hred.mem_PSPACE maxGenReach_mem_PSPACE

/-! ### `MaxGenReachPromise ∈ PSPACE` via Bounded Existential Quantification (Savitch) -/

/-- The distinct target indices of `G` selected by a pledge bitvector `w`. -/
@[expose]
def selectedTargetIndices (G : GenReachGame) (w : List Bool) : List ℕ :=
  (distinctTargetIndices G).filter fun i => w.getD i false

/-- The game keeping only the target rows indexed by `selectedTargetIndices G w`. -/
@[expose]
def filterTargetsGame (G : GenReachGame) (w : List Bool) : GenReachGame where
  numVerts := G.numVerts
  adj := G.adj
  deadlockFree := G.deadlockFree
  start := G.start
  isEve := G.isEve
  numTargets := (selectedTargetIndices G w).length
  targets j v :=
    let idx := (selectedTargetIndices G w)[j.val]'j.isLt
    (targetRow G idx).getD v.val false

theorem filterTargetsGame_targetSet_eq (G : GenReachGame) (w : List Bool)
    (j : Fin (filterTargetsGame G w).numTargets) :
    (filterTargetsGame G w).targetSet j =
      G.targetSet ⟨(selectedTargetIndices G w)[j.val]'j.isLt,
        (mem_distinctTargetIndices_iff.mp
          (List.mem_filter.mp (List.getElem_mem j.isLt)).1).1⟩ := by
  ext v
  let idx : Fin G.numTargets := ⟨(selectedTargetIndices G w)[j.val]'j.isLt,
    (mem_distinctTargetIndices_iff.mp
      (List.mem_filter.mp (List.getElem_mem j.isLt)).1).1⟩
  have h1 : v ∈ (filterTargetsGame G w).targetSet j ↔
      (targetRow G idx.val).getD v.val false = true :=
    (filterTargetsGame G w).mem_targetSet
  have h2 : v ∈ G.targetSet idx ↔ G.targets idx v = true := G.mem_targetSet
  have hrow := getD_targetRow G idx v
  exact h1.trans ((iff_of_eq (congrArg (· = true) hrow)).trans h2.symm)

theorem filterTargetsGame_targetFamily_eq (G : GenReachGame) (w : List Bool) :
    (filterTargetsGame G w).targetFamily ⊆ G.targetFamily ∧
    (filterTargetsGame G w).targetFamily.card = (selectedTargetIndices G w).length := by
  classical
  have hsub : (filterTargetsGame G w).targetFamily ⊆ G.targetFamily := by
    intro F hF
    obtain ⟨j, rfl⟩ := (filterTargetsGame G w).mem_targetFamily.mp hF
    rw [filterTargetsGame_targetSet_eq]
    exact G.mem_targetFamily.mpr ⟨_, rfl⟩
  refine ⟨hsub, ?_⟩
  have hinj : Function.Injective (filterTargetsGame G w).targetSet := by
    intro j₁ j₂ heq
    rw [filterTargetsGame_targetSet_eq, filterTargetsGame_targetSet_eq] at heq
    have hrow := (targetRow_eq_iff G _ _).mpr heq
    have hm1 := (mem_distinctTargetIndices_iff.mp
      (List.mem_filter.mp (List.getElem_mem j₁.isLt)).1).2
    have hm2 := (mem_distinctTargetIndices_iff.mp
      (List.mem_filter.mp (List.getElem_mem j₂.isLt)).1).2
    have hval_eq : (selectedTargetIndices G w)[j₁.val]'j₁.isLt =
        (selectedTargetIndices G w)[j₂.val]'j₂.isLt := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2 _ hlt hrow
      · exact hm1 _ hgt hrow.symm
    have hnd : (selectedTargetIndices G w).Nodup := (nodup_distinctTargetIndices G).filter _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval_eq)
  rw [GenReachGame.targetFamily_eq_image, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]
  rfl

theorem filterTargetsGame_evWinsGenReach_iff (G : GenReachGame) (w : List Bool) :
    (filterTargetsGame G w).EvWinsGenReach ↔
      G.EvWinsGenReachFamilyFrom G.start (filterTargetsGame G w).targetFamily := by
  have hplay : ∀ (σ : (filterTargetsGame G w).EveStrategy) (τ : G.AdamStrategy) (k : ℕ),
      (filterTargetsGame G w).playPrefix σ ⟨τ.move, τ.valid⟩ (filterTargetsGame G w).start k =
        G.playPrefix ⟨σ.move, σ.valid⟩ τ G.start k := by
    intro σ τ k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [GenReachGame.playPrefix_succ, ih]
      rfl
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨σ.move, σ.valid⟩, fun τ F hF => ?_⟩
    obtain ⟨n, hn⟩ := hσ ⟨τ.move, τ.valid⟩ F hF
    refine ⟨n, ?_⟩
    have hp : (filterTargetsGame G w).play σ ⟨τ.move, τ.valid⟩ (filterTargetsGame G w).start n =
        G.play ⟨σ.move, σ.valid⟩ τ G.start n := congrArg Prod.snd (hplay σ τ n)
    rwa [← hp]
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨σ.move, σ.valid⟩, fun τ F hF => ?_⟩
    obtain ⟨n, hn⟩ := hσ ⟨τ.move, τ.valid⟩ F hF
    refine ⟨n, ?_⟩
    have hp : (filterTargetsGame G w).play ⟨σ.move, σ.valid⟩ τ (filterTargetsGame G w).start n =
        G.play σ ⟨τ.move, τ.valid⟩ G.start n := congrArg Prod.snd (hplay ⟨σ.move, σ.valid⟩
          ⟨τ.move, τ.valid⟩ n)
    rwa [hp]

@[fun_prop]
private theorem computableInPolyTime_selectedTargetIndices :
    ComputableInPolyTime (fun p : GenReachGame × List Bool => selectedTargetIndices p.1 p.2)
      (encPair encGame encBits) (encList encUnary) := by
  refine filterWithInput
    (computableInPolyTime_distinctTargetIndices.comp (fst encGame encBits)) ?_
  exact bitsGetDWithInput ((snd encGame encBits).comp (fst (encPair encGame encBits) encUnary))
    (snd (encPair encGame encBits) encUnary) false

@[fun_prop]
private theorem computableInPolyTime_filterTargetsGame :
    ComputableInPolyTime (fun p : GenReachGame × List Bool => filterTargetsGame p.1 p.2)
      (encPair encGame encBits) encGame := by
  let encA := encPair encGame encBits
  have hG := fst encGame encBits
  have hN := computableInPolyTime_numVerts.comp hG
  have hs := computableInPolyTime_startVal.comp hG
  have hsel := computableInPolyTime_selectedTargetIndices
  have hr := (length_list encUnary).comp hsel
  refine computableInPolyTime_toGame hN hs hr
    ((computableInPolyTime_adjBits.comp hG).of_enc_eq fun _ => rfl)
    ((computableInPolyTime_isEveBits.comp hG).of_enc_eq fun _ => rfl) ?_
  have htgt : ComputableInPolyTime
      (fun p : GenReachGame × List Bool =>
        (selectedTargetIndices p.1 p.2).flatMap fun idx => targetRow p.1 idx)
      encA encBits := by
    refine flatMapToBitsWithInput hsel ?_
    exact computableInPolyTime_targetRow.comp
      ((hG.comp (fst encA encUnary)).prod (snd encA encUnary))
  refine htgt.of_enc_eq fun p => congrArg encBits ?_
  set H := filterTargetsGame p.1 p.2
  have hlen_flat : ∀ (ls : List ℕ), (∀ a ∈ ls, a < p.1.numTargets) →
      (ls.flatMap fun a => targetRow p.1 a).length = ls.length * p.1.numVerts := by
    intro ls hsub
    rw [List.length_flatMap]
    have hmap : (ls.map fun a => (targetRow p.1 a).length) =
        List.replicate ls.length p.1.numVerts := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map] at hi
      simpa using length_targetRow (hsub _ (List.getElem_mem hi))
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hsub_sel : ∀ a ∈ selectedTargetIndices p.1 p.2, a < p.1.numTargets := fun a ha =>
    (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp ha).1).1
  have hlen_rhs : ((selectedTargetIndices p.1 p.2).flatMap fun idx => targetRow p.1 idx).length =
      H.numTargets * H.numVerts := hlen_flat _ hsub_sel
  refine List.ext_getElem (by rw [H.length_targetBits, hlen_rhs]) fun idx h1 h2 => ?_
  rw [H.length_targetBits] at h1
  have hNpos : 0 < H.numVerts := p.1.numVerts_pos
  have hj : idx / H.numVerts < H.numTargets :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
  have hv : idx % H.numVerts < H.numVerts := Nat.mod_lt _ hNpos
  have hget := H.getD_targetBits ⟨idx / H.numVerts, hj⟩ ⟨idx % H.numVerts, hv⟩
  have hdm : idx / H.numVerts * H.numVerts + idx % H.numVerts = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx H.numVerts
  rw [hdm, List.getD_eq_getElem _ _ (by rw [H.length_targetBits]; exact h1)] at hget
  rw [hget]
  -- Index into `flatMap` of fixed-width rows of length `p.1.numVerts`
  have hflat : ∀ (ls : List ℕ) (hsub : ∀ a ∈ ls, a < p.1.numTargets) (k : ℕ)
      (hk : k < ls.length * p.1.numVerts),
      (ls.flatMap fun a => targetRow p.1 a)[k]'(by rw [hlen_flat ls hsub]; exact hk) =
      (targetRow p.1 (ls[k / p.1.numVerts]'(Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq hk (Nat.mul_comm _ _))))).getD (k % p.1.numVerts) false := by
    intro ls
    induction ls with
    | nil => intro _ k hk; simp at hk
    | cons a ls ih =>
      intro hsub k hk
      have ha : a < p.1.numTargets := hsub a (List.mem_cons_self ..)
      have hlen_a : (targetRow p.1 a).length = p.1.numVerts := length_targetRow ha
      simp only [List.flatMap_cons]
      by_cases hkn : k < p.1.numVerts
      · rw [List.getElem_append_left (by omega)]
        have hdiv0 : k / p.1.numVerts = 0 := Nat.div_eq_of_lt hkn
        have hmod : k % p.1.numVerts = k := Nat.mod_eq_of_lt hkn
        simp only [hdiv0, hmod, List.getElem_cons_zero]
        rw [List.getD_eq_getElem _ _ (by omega)]
      · rw [List.getElem_append_right (by omega)]
        have hk' : k - p.1.numVerts < ls.length * p.1.numVerts := by
          simp only [List.length_cons, Nat.add_mul, one_mul] at hk; omega
        have hdiv : k / p.1.numVerts = (k - p.1.numVerts) / p.1.numVerts + 1 := by
          have hNpos' : 0 < p.1.numVerts := p.1.numVerts_pos
          exact Nat.div_eq_sub_div hNpos' (by omega : p.1.numVerts ≤ k)
        have hmod : k % p.1.numVerts = (k - p.1.numVerts) % p.1.numVerts := by
          exact Nat.mod_eq_sub_mod (by omega)
        have hih := ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) (k - p.1.numVerts) hk'
        simp only [hlen_a]
        rw [hih]
        simp only [hdiv, hmod, List.getElem_cons_succ]
  exact (hflat (selectedTargetIndices p.1 p.2) hsub_sel idx h1).symm

/-- **Theorem 10(2) Upper Bound (`thm:maxgrp2p`, `main.tex:796`)**:
`MaxGenReachPromise ∈ PSPACE`. -/
theorem maxGenReachPromise_mem_PSPACE : MaxGenReachPromise ∈ PSPACE encMaxGenReach := by
  let B : Set (MaxGenReachInstance × List Bool) :=
    {p | p.1.threshold ≤ (selectedTargetIndices p.1.game p.2).length ∧
      filterTargetsGame p.1.game p.2 ∈ GenReach}
  have hB1 : {p : MaxGenReachInstance × List Bool |
      p.1.threshold ≤ (selectedTargetIndices p.1.game p.2).length} ∈
      PSPACE (encPair encMaxGenReach encBits) := by
    apply P_subset_PSPACE
    refine ⟨fun p => decide (p.1.threshold ≤ (selectedTargetIndices p.1.game p.2).length), ?_,
      fun p => by simp⟩
    have hG := computableInPolyTime_maxGenReach_game.comp (fst encMaxGenReach encBits)
    have hk := computableInPolyTime_maxGenReach_threshold.comp (fst encMaxGenReach encBits)
    have hsel := computableInPolyTime_selectedTargetIndices.comp
      (hG.prod (snd encMaxGenReach encBits))
    exact binary_le' hk (unary_to_binary.comp ((length_list encUnary).comp hsel))
  have hB2 : {p : MaxGenReachInstance × List Bool |
      filterTargetsGame p.1.game p.2 ∈ GenReach} ∈ PSPACE (encPair encMaxGenReach encBits) := by
    have hred : PolyTimeReducible (encPair encMaxGenReach encBits) encGame
        {p : MaxGenReachInstance × List Bool | filterTargetsGame p.1.game p.2 ∈ GenReach}
        GenReach :=
      ⟨fun p => filterTargetsGame p.1.game p.2,
        computableInPolyTime_filterTargetsGame.comp
          ((computableInPolyTime_maxGenReach_game.comp (fst encMaxGenReach encBits)).prod
            (snd encMaxGenReach encBits)),
        fun _ => Iff.rfl⟩
    exact hred.mem_PSPACE genReach_mem_PSPACE
  have hB : B ∈ PSPACE (encPair encMaxGenReach encBits) := inter_mem_PSPACE hB1 hB2
  have hℓ : ComputableInPolyTime (fun x : MaxGenReachInstance => x.game.numTargets)
      encMaxGenReach encUnary :=
    computableInPolyTime_numTargets.comp computableInPolyTime_maxGenReach_game
  have hps := setOf_exists_mem_PSPACE hB hℓ
  have heq : {x : MaxGenReachInstance |
      ∃ w : List Bool, w.length = x.game.numTargets ∧ (x, w) ∈ B} = MaxGenReachPromise := by
    classical
    ext ⟨G, k⟩
    simp only [Set.mem_ofPred_eq, B, mem_MaxGenReachPromise_iff, mem_GenReach_iff,
      GenReachGame.evWinsMaxGenReachPromise_iff, GenReachGame.evWinsMaxGenReachPromiseFrom_iff]
    constructor
    · rintro ⟨w, -, hcard, hwin⟩
      obtain ⟨hsub, hfc⟩ := filterTargetsGame_targetFamily_eq G w
      exact ⟨(filterTargetsGame G w).targetFamily, hsub, hfc ▸ hcard,
        (filterTargetsGame_evWinsGenReach_iff G w).mp hwin⟩
    · rintro ⟨F', hsub, hcard, hwin⟩
      let w : List Bool := (List.range G.numTargets).map fun i =>
        if hi : i < G.numTargets then decide (G.targetSet ⟨i, hi⟩ ∈ F') else false
      have hw_len : w.length = G.numTargets := by simp [w]
      have hfam_eq : (filterTargetsGame G w).targetFamily = F' := by
        ext F
        constructor
        · intro hF
          obtain ⟨j, rfl⟩ := (filterTargetsGame G w).mem_targetFamily.mp hF
          rw [filterTargetsGame_targetSet_eq]
          have hmem := List.mem_filter.mp (List.getElem_mem j.isLt)
          have hi_lt : (selectedTargetIndices G w)[j.val]'j.isLt < G.numTargets :=
            (mem_distinctTargetIndices_iff.mp hmem.1).1
          have hget : w.getD ((selectedTargetIndices G w)[j.val]'j.isLt) false = true := hmem.2
          rw [List.getD_eq_getElem _ _ (by rw [hw_len]; exact hi_lt)] at hget
          simp only [w, List.getElem_map, List.getElem_range, hi_lt, ↓reduceDIte,
            decide_eq_true_eq] at hget
          exact hget
        · intro hF
          obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp (hsub hF)
          have hex : ∃ idx < G.numTargets, targetRow G idx = targetRow G i₀.val :=
            ⟨i₀.val, i₀.isLt, rfl⟩
          let idx := Nat.find hex
          have hidx := Nat.find_spec hex
          have hmin : ∀ m < idx, targetRow G m ≠ targetRow G i₀.val := fun m hm heq =>
            Nat.find_min hex hm ⟨hm.trans hidx.1, heq⟩
          have hset : G.targetSet ⟨idx, hidx.1⟩ = G.targetSet i₀ :=
            (targetRow_eq_iff G ⟨idx, hidx.1⟩ i₀).mp hidx.2
          have hidx_sel : idx ∈ selectedTargetIndices G w := by
            rw [selectedTargetIndices, List.mem_filter]
            refine ⟨mem_distinctTargetIndices_iff.mpr
              ⟨hidx.1, fun m hm heq => hmin m hm (heq.trans hidx.2)⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [hw_len]; exact hidx.1)]
            dsimp only [w]
            simp only [List.getElem_map, List.getElem_range]
            split_ifs
            · rw [hset, decide_eq_true_eq]
              exact hF
            · exact absurd hidx.1 (by assumption)
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hidx_sel
          refine (filterTargetsGame G w).mem_targetFamily.mpr ⟨⟨j, hj⟩, ?_⟩
          rw [filterTargetsGame_targetSet_eq]
          have hfin : (⟨(selectedTargetIndices G w)[j]'hj,
              (mem_distinctTargetIndices_iff.mp
                (List.mem_filter.mp (List.getElem_mem hj)).1).1⟩ : Fin G.numTargets) =
              ⟨idx, hidx.1⟩ := Fin.ext hj_eq
          exact (congrArg G.targetSet hfin).trans hset
      refine ⟨w, hw_len, ?_, ?_⟩
      · have hfc := (filterTargetsGame_targetFamily_eq G w).2
        rw [hfam_eq] at hfc
        exact hfc ▸ hcard
      · rw [filterTargetsGame_evWinsGenReach_iff, hfam_eq]
        exact hwin
  rwa [heq] at hps

/-! ### PSPACE-Completeness Assemblies (Theorems 1, 9(1), 10(2)) -/

/-- **Theorem 1 (`main.tex:195`)**: `GenReach` is `PSPACE`-complete. -/
theorem genReach_pspaceComplete : PSPACEComplete encGame GenReach :=
  ⟨genReach_mem_PSPACE, genReach_pspaceHard⟩

/-- **Theorem 1(1) (`main.tex:195`)**: `GenReachSizeThree` is `PSPACE`-complete. -/
theorem genReachSizeThree_pspaceComplete : PSPACEComplete encGame GenReachSizeThree := by
  refine ⟨?_, genReachSizeThree_pspaceHard⟩
  have hcard : {G : GenReachGame | G.AllTargetsCard 3} ∈ PSPACE encGame :=
    P_subset_PSPACE ⟨allTargetsCardBool 3, computableInPolyTime_allTargetsCardBool 3,
      fun G => (allTargetsCardBool_eq_true_iff 3 G).symm⟩
  exact inter_mem_PSPACE hcard genReach_mem_PSPACE

/-- **Theorem 9(1) (`thm:maxgr2p`, `main.tex:729`)**: `MaxGenReach` is `PSPACE`-complete. -/
theorem maxGenReach_pspaceComplete : PSPACEComplete encMaxGenReach MaxGenReach :=
  ⟨maxGenReach_mem_PSPACE, maxGenReach_pspaceHard⟩

/-- **Theorem 9(1) (`thm:maxgr2p`, `main.tex:729`)**: `MaxGenReachSizeTwo` is `PSPACE`-complete. -/
theorem maxGenReachSizeTwo_pspaceComplete : PSPACEComplete encMaxGenReach MaxGenReachSizeTwo := by
  refine ⟨?_, maxGenReachSizeTwo_pspaceHard⟩
  have hcard : {x : MaxGenReachInstance | x.game.AllTargetsCard 2} ∈ PSPACE encMaxGenReach :=
    P_subset_PSPACE ⟨fun x => allTargetsCardBool 2 x.game,
      (computableInPolyTime_allTargetsCardBool 2).comp computableInPolyTime_maxGenReach_game,
      fun x => (allTargetsCardBool_eq_true_iff 2 x.game).symm⟩
  exact inter_mem_PSPACE hcard maxGenReach_mem_PSPACE

/-- **Theorem 10(2) (`thm:maxgrp2p`, `main.tex:763`)**: `MaxGenReachPromise` is
`PSPACE`-complete. -/
theorem maxGenReachPromise_pspaceComplete : PSPACEComplete encMaxGenReach MaxGenReachPromise :=
  ⟨maxGenReachPromise_mem_PSPACE, maxGenReachPromise_pspaceHard⟩

/-- **Theorem 10(2) (`thm:maxgrp2p`, `main.tex:763`)**: `MaxGenReachPromiseSizeThree` is
`PSPACE`-complete. -/
theorem maxGenReachPromiseSizeThree_pspaceComplete :
    PSPACEComplete encMaxGenReach MaxGenReachPromiseSizeThree := by
  refine ⟨?_, maxGenReachPromiseSizeThree_pspaceHard⟩
  have hcard : {x : MaxGenReachInstance | x.game.AllTargetsCard 3} ∈ PSPACE encMaxGenReach :=
    P_subset_PSPACE ⟨fun x => allTargetsCardBool 3 x.game,
      (computableInPolyTime_allTargetsCardBool 3).comp computableInPolyTime_maxGenReach_game,
      fun x => (allTargetsCardBool_eq_true_iff 3 x.game).symm⟩
  exact inter_mem_PSPACE hcard maxGenReachPromise_mem_PSPACE

end Papers.arxiv_2509_14091
