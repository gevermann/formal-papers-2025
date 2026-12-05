module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log

/-!
# Tight BFS-Level and Timestamp-Interval Linearization Bounds (Section 6)

Formalizes the two sharper combinatorial bounds of Section 6 of `arXiv:2504.17327` unconditionally
under standard Lean axioms:

* Lemma `\ref{lemm:long_path_lower_bound}` (`main.tex:581-595`): if BFS from `s` partitions `G`
  into `d` levels, then `2^(|V| - d) ≤ ℓ(G, s)`, yielding `|V| - d ≤ log₂ ℓ(G, s)` and
  `nonBottleneckCount G s ≤ 2 * Nat.log 2 ℓ(G, s)`.
* Lemma `\ref{lemm:intervals_to_linearizations_better}` (`main.tex:601-606`): unconditionally for
  Dijkstra's timestamp intervals `[a_v, b_v]` on `V \ {s}`,
  `∏_{v ≠ s} (b_v - a_v) ≤ |Z|^6 ≤ ℓ(G, s)^6`, yielding
  `∑_{v ≠ s} log₂(b_v - a_v) ≤ 6 * log₂ ℓ(G, s)` and
  `∑_{v ≠ s} Nat.log 2 (b_v - a_v) ≤ 11 * Nat.log 2 ℓ(G, s)` (exact `0` when `ℓ(G, s) = 1`).

## Main results

* `Papers.arxiv_2504_17327.long_path_lower_bound`:
  Lemma `\ref{lemm:long_path_lower_bound}` (`main.tex:581-595`).
* `Papers.arxiv_2504_17327.prod_shifted_intervals_le_card_pow_six`:
  Pure interval form `∏ (b_i - i) ≤ |Z|^6`.
* `Papers.arxiv_2504_17327.intervals_to_linearizations_better`:
  Lemma `\ref{lemm:intervals_to_linearizations_better}` (`main.tex:601-606`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u

/-! ## Lemma `\ref{lemm:long_path_lower_bound}` (`main.tex:581-595`) -/

section LongPathLowerBound

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem two_pow_sub_one_le_factorial (m : ℕ) : 2 ^ (m - 1) ≤ Nat.factorial m := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hstep : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      have hfac : Nat.factorial (r + 2) = (r + 2) * Nat.factorial (r + 1) := rfl
      have hr : 2 ≤ r + 2 := by omega
      calc 2 ^ (r + 2 - 1) = 2 * 2 ^ (r + 1 - 1) := by simpa using hstep
        _ ≤ (r + 2) * Nat.factorial (r + 1) := Nat.mul_le_mul hr ih
        _ = Nat.factorial (r + 2) := hfac.symm

/-- Lemma `\ref{lemm:long_path_lower_bound}` (`main.tex:581-595`):
if BFS from `s` partitions `G` into `d = bfsDepth G s` levels, then `2^(|V| - d) ≤ ℓ(G, s)`,
hence `|V| - d ≤ Nat.log 2 ℓ(G, s)`, `|V| - d ≤ log₂ ℓ(G, s)`, and
`nonBottleneckCount G s ≤ 2 * Nat.log 2 ℓ(G, s)`. -/
theorem long_path_lower_bound (G : Digraph V) {s : V} (hreach : AllReachable G s) :
    2 ^ (Fintype.card V - bfsDepth G s) ≤ numLinearizations G s ∧
    Fintype.card V - bfsDepth G s ≤ Nat.log 2 (numLinearizations G s) ∧
    ((Fintype.card V - bfsDepth G s : ℕ) : ℝ) ≤ Real.logb 2 (numLinearizations G s : ℝ) ∧
    nonBottleneckCount G s ≤ 2 * Nat.log 2 (numLinearizations G s) := by
  classical
  -- Step 1: Build one fixed BFS-level-respecting bijection `L₀ : Fin n ≃ {v : V // v ≠ s}`.
  let e₀ : {v : V // v ≠ s} ≃ Fin (Fintype.card {v : V // v ≠ s}) := Fintype.equivFin _
  let key : {v : V // v ≠ s} → ℝ := fun v ↦
    ((hopDist G s v.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ v).1 : ℕ) : ℝ)
  have hkey_inj : Function.Injective key := by
    intro a b hab
    dsimp only [key] at hab
    have hnat : hopDist G s a.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ a).1 =
        hopDist G s b.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ b).1 := by
      exact_mod_cast hab
    have ha_lt : (e₀ a).1 < Fintype.card {v : V // v ≠ s} + 1 := Nat.lt_succ_of_lt (e₀ a).2
    have hb_lt : (e₀ b).1 < Fintype.card {v : V // v ≠ s} + 1 := Nat.lt_succ_of_lt (e₀ b).2
    have hmod := congrArg (· % (Fintype.card {v : V // v ≠ s} + 1)) hnat
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
    exact e₀.injective (Fin.ext hmod)
  obtain ⟨L₀, hL₀_mono⟩ := exists_sort_equiv hkey_inj
  have hL₀_hop_mono : Monotone (fun i ↦ hopDist G s (L₀ i).1) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hkey_lt_r : key (L₀ i) < key (L₀ j) := hL₀_mono hlt
      dsimp only [key] at hkey_lt_r
      have hkey_lt : hopDist G s (L₀ i).1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ (L₀ i)).1 <
          hopDist G s (L₀ j).1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ (L₀ j)).1 := by
        exact_mod_cast hkey_lt_r
      by_contra hgt
      dsimp only at hgt
      have hge : hopDist G s (L₀ j).1 + 1 ≤ hopDist G s (L₀ i).1 := by omega
      have h1 : (hopDist G s (L₀ j).1 + 1) * (Fintype.card {v : V // v ≠ s} + 1) ≤
          hopDist G s (L₀ i).1 * (Fintype.card {v : V // v ≠ s} + 1) :=
        Nat.mul_le_mul_right _ hge
      have h2 := (e₀ (L₀ j)).2
      rw [Nat.add_mul, one_mul] at h1
      omega
  -- Step 2: Every BFS-level-respecting permutation `L` is a valid linearization of `(G, s)`.
  let par : {v : V // v ≠ s} → V := fun v ↦
    Classical.choose (exists_bfs_parent G (AllReachable.to_reachable G hreach v.1) v.2)
  have hpar_adj : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1 := fun v ↦
    (Classical.choose_spec (exists_bfs_parent G (AllReachable.to_reachable G hreach v.1) v.2)).2.1
  have hpar_hop : ∀ v : {v : V // v ≠ s}, hopDist G s (par v) + 1 = hopDist G s v.1 := fun v ↦
    (Classical.choose_spec (exists_bfs_parent G (AllReachable.to_reachable G hreach v.1) v.2)).2.2
  have hlin_of_hop_mono : ∀ L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s},
      Monotone (fun i ↦ hopDist G s (L i).1) → IsLinearization G s L := by
    intro L hmono
    let rk : V → ℝ := fun v ↦ if hv : v = s then 0 else ((L.symm ⟨v, hv⟩).1 + 1 : ℝ)
    have hrk_s : rk s = 0 := by simp [rk]
    have hrk_nn : ∀ v, 0 ≤ rk v := fun v ↦ by
      by_cases hv : v = s
      · simp [rk, hv]
      · simp only [rk, hv, ↓reduceDIte]; positivity
    have hrk_lt : ∀ v : {v : V // v ≠ s}, rk (par v) < rk v.1 := by
      intro v
      simp only [rk, v.2, ↓reduceDIte]
      by_cases hp : par v = s
      · simp only [hp, ↓reduceDIte]; positivity
      · simp only [hp, ↓reduceDIte]
        have hidx : L.symm ⟨par v, hp⟩ < L.symm v := by
          by_contra hnot
          push Not at hnot
          have hge := hmono hnot
          simp only [Equiv.apply_symm_apply] at hge
          have := hpar_hop v
          omega
        have hnat : (L.symm ⟨par v, hp⟩).1 < (L.symm v).1 := hidx
        exact_mod_cast Nat.add_lt_add_right hnat 1
    let M : ℝ := (Fintype.card {v : V // v ≠ s} : ℝ) + 2
    have hM : ∀ v, rk v < M := fun v ↦ by
      by_cases hv : v = s
      · simp only [rk, hv, ↓reduceDIte, M]; positivity
      · simp only [rk, hv, ↓reduceDIte, M]
        have hlt : ((L.symm ⟨v, hv⟩).1 : ℝ) < (Fintype.card {v : V // v ≠ s} : ℝ) := by
          exact_mod_cast (L.symm ⟨v, hv⟩).2
        linarith
    obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
      spDist_eq_rank_of_arborescence G par hpar_adj rk hrk_s hrk_nn hrk_lt M hM
    have hord : IsDistOrder G w' s L := IsDistOrder.mk G fun i j hij ↦ by
      dsimp only
      rw [hw'_dist (L i).1, hw'_dist (L j).1]
      simp only [rk, (L i).2, (L j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      have hnat : i.1 < j.1 := hij
      exact_mod_cast Nat.add_lt_add_right hnat 1
    exact (isLinearization_iff G).mpr
      ⟨w', hw'_pos, hasDistinctDists_of_isDistOrder G hw'_pos hreach hord, hord⟩
  -- Step 3: Inject `Π k : Fin (bfsDepth G s), Equiv.Perm (bfsLevel G s k.1)` into `linearizations`.
  let d := bfsDepth G s
  let actOnV (π : ∀ k : Fin d, Equiv.Perm (bfsLevel G s k.1)) (v : {v : V // v ≠ s}) :
      {v : V // v ≠ s} :=
    let k : Fin d := ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩
    let mem : v.1 ∈ bfsLevel G s k.1 := (mem_bfsLevel_iff G s k.1 v.1).mpr rfl
    let img := π k ⟨v.1, mem⟩
    ⟨img.1, fun hs ↦ by
      have hhop : hopDist G s img.1 = k.1 := (mem_bfsLevel_iff G s k.1 img.1).mp img.2
      rw [hs, hopDist_self G] at hhop
      exact v.2 (eq_of_hopDist_zero G (AllReachable.to_reachable G hreach v.1) hhop.symm)⟩
  have hact_hop : ∀ π v, hopDist G s (actOnV π v).1 = hopDist G s v.1 := fun π v ↦
    (mem_bfsLevel_iff G s (hopDist G s v.1) _).mp (π ⟨hopDist G s v.1, _⟩ ⟨v.1, _⟩).2
  let actEquiv (π : ∀ k : Fin d, Equiv.Perm (bfsLevel G s k.1)) :
      Equiv.Perm {v : V // v ≠ s} :=
    { toFun := actOnV π
      invFun := actOnV (fun k ↦ (π k).symm)
      left_inv := fun v ↦ by
        apply Subtype.ext
        dsimp only [actOnV]
        have h1 : hopDist G s (π ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩
            ⟨v.1, (mem_bfsLevel_iff G s _ v.1).mpr rfl⟩).1 = hopDist G s v.1 :=
          hact_hop π v
        have hfin : (⟨hopDist G s (π ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩
            ⟨v.1, (mem_bfsLevel_iff G s _ v.1).mpr rfl⟩).1,
            hopDist_lt_bfsDepth G s _⟩ : Fin d) =
            ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩ := Fin.ext h1
        set k : Fin d := ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩
        have hsub : ∀ (k' : Fin d) (_hk' : k' = k) (w : bfsLevel G s k'.1)
            (_hw : w.1 = (π k ⟨v.1, (mem_bfsLevel_iff G s k.1 v.1).mpr rfl⟩).1),
            ((π k').symm w).1 = v.1 := by
          rintro k' rfl w hw
          have hweq : w = π k ⟨v.1, (mem_bfsLevel_iff G s k.1 v.1).mpr rfl⟩ := Subtype.ext hw
          rw [hweq, Equiv.symm_apply_apply]
        exact hsub _ hfin _ rfl
      right_inv := fun v ↦ by
        apply Subtype.ext
        dsimp only [actOnV]
        have h1 : hopDist G s ((π ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩).symm
            ⟨v.1, (mem_bfsLevel_iff G s _ v.1).mpr rfl⟩).1 = hopDist G s v.1 :=
          hact_hop (fun k ↦ (π k).symm) v
        have hfin : (⟨hopDist G s ((π ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩).symm
            ⟨v.1, (mem_bfsLevel_iff G s _ v.1).mpr rfl⟩).1,
            hopDist_lt_bfsDepth G s _⟩ : Fin d) =
            ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩ := Fin.ext h1
        set k : Fin d := ⟨hopDist G s v.1, hopDist_lt_bfsDepth G s v.1⟩
        have hsub : ∀ (k' : Fin d) (_hk' : k' = k) (w : bfsLevel G s k'.1)
            (_hw : w.1 = ((π k).symm ⟨v.1, (mem_bfsLevel_iff G s k.1 v.1).mpr rfl⟩).1),
            (π k' w).1 = v.1 := by
          rintro k' rfl w hw
          have hweq : w = (π k).symm ⟨v.1, (mem_bfsLevel_iff G s k.1 v.1).mpr rfl⟩ :=
            Subtype.ext hw
          rw [hweq, Equiv.apply_symm_apply]
        exact hsub _ hfin _ rfl }
  have hcard_prod_le : Fintype.card (∀ k : Fin d, Equiv.Perm (bfsLevel G s k.1)) ≤
      numLinearizations G s := by
    rw [numLinearizations_eq, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun π ↦ L₀.trans (actEquiv π)) ?_ ?_
    · intro π _
      simp only [Finset.mem_coe, mem_linearizations_iff]
      apply hlin_of_hop_mono
      intro i j hij
      simp only [Equiv.trans_apply, actEquiv, Equiv.coe_fn_mk, hact_hop]
      exact hL₀_hop_mono hij
    · intro π₁ _ π₂ _ heq
      dsimp only at heq
      funext k
      apply Equiv.ext
      intro u
      by_cases hk0 : k.1 = 0
      · have hu1 : (π₁ k u).1 = s :=
          eq_of_hopDist_zero G (AllReachable.to_reachable G hreach _)
            (hk0 ▸ (mem_bfsLevel_iff G s k.1 _).mp (π₁ k u).2)
        have hu2 : (π₂ k u).1 = s :=
          eq_of_hopDist_zero G (AllReachable.to_reachable G hreach _)
            (hk0 ▸ (mem_bfsLevel_iff G s k.1 _).mp (π₂ k u).2)
        exact Subtype.ext (hu1.trans hu2.symm)
      · have hus : u.1 ≠ s := fun h ↦ by
          have hhop := (mem_bfsLevel_iff G s k.1 u.1).mp u.2
          rw [h, hopDist_self G] at hhop
          exact hk0 hhop.symm
        have happ := congrArg (fun f : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} ↦
          (f (L₀.symm ⟨u.1, hus⟩)).1) heq
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, actEquiv, Equiv.coe_fn_mk,
          actOnV] at happ
        have hk_eq : (⟨hopDist G s u.1, hopDist_lt_bfsDepth G s u.1⟩ : Fin d) = k :=
          Fin.ext ((mem_bfsLevel_iff G s k.1 u.1).mp u.2)
        have hsub : ∀ (k' : Fin d) (_hk' : k' = k) (w : bfsLevel G s k'.1) (_hw : w.1 = u.1),
            (π₁ k' w).1 = (π₂ k' w).1 → π₁ k u = π₂ k u := by
          rintro k' rfl w hw he
          have hwu : w = u := Subtype.ext hw
          rw [hwu] at he
          exact Subtype.ext he
        exact hsub _ hk_eq _ rfl happ
  -- Step 4: `2^(|V| - d) ≤ ∏ k, |L_k|! = Fintype.card (Π k, Perm L_k) ≤ ℓ(G, s)`.
  have hge1 : ∀ k : Fin d, 1 ≤ (bfsLevel G s k.1).card := fun k ↦
    Finset.card_pos.mpr (bfsLevel_nonempty G hreach k.2)
  have hsum_sub : ∑ k : Fin d, ((bfsLevel G s k.1).card - 1) = Fintype.card V - d := by
    have hsum_all : ∑ k : Fin d, (bfsLevel G s k.1).card = Fintype.card V := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bfsLevel G s k).card) d]
      exact sum_card_bfsLevel G s
    have hadd : (∑ k : Fin d, ((bfsLevel G s k.1).card - 1)) + d = Fintype.card V := by
      calc (∑ k : Fin d, ((bfsLevel G s k.1).card - 1)) + d
          = ∑ k : Fin d, (((bfsLevel G s k.1).card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
        _ = ∑ k : Fin d, (bfsLevel G s k.1).card := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have := hge1 k; omega
        _ = Fintype.card V := hsum_all
    omega
  have hpow_le : 2 ^ (Fintype.card V - d) ≤ numLinearizations G s := by
    calc 2 ^ (Fintype.card V - d)
        = 2 ^ (∑ k : Fin d, ((bfsLevel G s k.1).card - 1)) := by rw [hsum_sub]
      _ = ∏ k : Fin d, 2 ^ ((bfsLevel G s k.1).card - 1) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ k : Fin d, Nat.factorial (bfsLevel G s k.1).card :=
          Finset.prod_le_prod fun k _ ↦ two_pow_sub_one_le_factorial _
      _ = Fintype.card (∀ k : Fin d, Equiv.Perm (bfsLevel G s k.1)) := by
          rw [Fintype.card_pi]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [Fintype.card_perm, Fintype.card_coe]
      _ ≤ numLinearizations G s := hcard_prod_le
  have hnat_log : Fintype.card V - d ≤ Nat.log 2 (numLinearizations G s) :=
    (Nat.le_log_iff_pow_le (by omega) (ne_of_gt (numLinearizations_pos G hreach))).mpr hpow_le
  have hreal_log : ((Fintype.card V - d : ℕ) : ℝ) ≤ Real.logb 2 (numLinearizations G s : ℝ) := by
    have hpow_r : (2 : ℝ) ^ (Fintype.card V - d) ≤ (numLinearizations G s : ℝ) := by
      exact_mod_cast hpow_le
    have h1 : (2 : ℝ) ^ ((Fintype.card V - d : ℕ) : ℝ) ≤ (numLinearizations G s : ℝ) := by
      simpa [Real.rpow_natCast] using hpow_r
    exact (Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast numLinearizations_pos G hreach)).mpr h1
  have hnb : nonBottleneckCount G s ≤ 2 * Nat.log 2 (numLinearizations G s) :=
    (nonBottleneckCount_bounds G hreach).2.trans (Nat.mul_le_mul_left 2 hnat_log)
  exact ⟨hpow_le, hnat_log, hreal_log, hnb⟩

end LongPathLowerBound

/-! ## Lemma `\ref{lemm:intervals_to_linearizations_better}` (`main.tex:601-606`) -/

section IntervalsToLinearizationsBetter

/-- Step 1: if `a i = i` and `i + 1 ≤ b i ≤ n`, letting `S = {i | b i - i ≥ 2}`,
then `2^|S| ≤ |Z|^2`. -/
private theorem two_pow_card_long_le_sq {n : ℕ} {b : Fin n → ℕ}
    (hlo : ∀ i : Fin n, i.1 + 1 ≤ b i) (hhi : ∀ i : Fin n, b i ≤ n) :
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
    let Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
    2 ^ S.card ≤ Z.card ^ 2 := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
  set Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
  let S₀ : Finset (Fin n) := S.filter fun i ↦ i.1 % 2 = 0
  let S₁ : Finset (Fin n) := S.filter fun i ↦ i.1 % 2 = 1
  have hcard_sum : S₀.card + S₁.card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hm : i.1 % 2 = 0
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨h, by omega⟩
    · rw [Finset.disjoint_left]; intro i h0 h1
      simp only [S₀, S₁, Finset.mem_filter] at h0 h1; omega
  have hex_S' : ∃ S' : Finset (Fin n), S' ⊆ S ∧ S.card ≤ 2 * S'.card ∧
      ∀ i ∈ S', ∀ hlt : i.1 + 1 < n, (⟨i.1 + 1, hlt⟩ : Fin n) ∉ S' := by
    by_cases hcmp : S₁.card ≤ S₀.card
    · refine ⟨S₀, Finset.filter_subset _ _, by omega, fun i hi hlt hmem ↦ ?_⟩
      simp only [S₀, Finset.mem_filter] at hi hmem; omega
    · refine ⟨S₁, Finset.filter_subset _ _, by omega, fun i hi hlt hmem ↦ ?_⟩
      simp only [S₁, Finset.mem_filter] at hi hmem; omega
  obtain ⟨S', hS'_sub, hS'_card, hS'_ind⟩ := hex_S'
  have hpow_le : 2 ^ S'.card ≤ Z.card := by
    rw [← Finset.card_powerset]
    let rT (T : Finset (Fin n)) (i : Fin n) : ℝ :=
      if i ∈ T then (i.1 : ℝ) + 3 / 2 else (i.1 : ℝ) + 1 / 4
    have hrT_inj : ∀ T : Finset (Fin n), Function.Injective (rT T) := by
      intro T i j hij
      dsimp only [rT] at hij
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · simp only [hi, hj, ↓reduceIte] at hij
        exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
      · simp only [hi, hj, ↓reduceIte] at hij
        have h4 : (4 * i.1 + 6 : ℕ) = 4 * j.1 + 1 := by
          exact_mod_cast
            (by push_cast; linarith : ((4 * i.1 + 6 : ℕ) : ℝ) = ((4 * j.1 + 1 : ℕ) : ℝ))
        omega
      · simp only [hi, hj, ↓reduceIte] at hij
        have h4 : (4 * i.1 + 1 : ℕ) = 4 * j.1 + 6 := by
          exact_mod_cast
            (by push_cast; linarith : ((4 * i.1 + 1 : ℕ) : ℝ) = ((4 * j.1 + 6 : ℕ) : ℝ))
        omega
      · simp only [hi, hj, ↓reduceIte] at hij
        exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
    let mapT (T : Finset (Fin n)) : Fin n ≃ Fin n :=
      Classical.choose (exists_sort_fin (hrT_inj T))
    have hmapT_mono : ∀ T, StrictMono (fun k ↦ rT T (mapT T k)) := fun T ↦
      Classical.choose_spec (exists_sort_fin (hrT_inj T))
    refine Finset.card_le_card_of_injOn mapT ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT
      simp only [Finset.mem_coe, Z, mem_finIntervalLinearizations_iff, realizesFinOrder_iff]
      refine ⟨rT T, fun i ↦ ?_, hmapT_mono T⟩
      dsimp only [rT]
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        have hiS : i ∈ S := hS'_sub (hT hi)
        have hbi : i.1 + 2 ≤ b i := (Finset.mem_filter.mp hiS).2
        have hbiR : (i.1 : ℝ) + 2 ≤ (b i : ℝ) := by exact_mod_cast hbi
        constructor <;> linarith
      · simp only [hi, ↓reduceIte]
        have hbiR : (i.1 : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast hlo i
        constructor <;> linarith
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      ext i
      by_cases hiS' : i ∈ S'
      · have hiS : i ∈ S := hS'_sub hiS'
        have hbi : i.1 + 2 ≤ b i := (Finset.mem_filter.mp hiS).2
        have hlt : i.1 + 1 < n := by have := hhi i; omega
        let i' : Fin n := ⟨i.1 + 1, hlt⟩
        have hi'_not1 : i' ∉ T₁ := fun h ↦ hS'_ind i hiS' hlt (hT₁ h)
        have hi'_not2 : i' ∉ T₂ := fun h ↦ hS'_ind i hiS' hlt (hT₂ h)
        have hiff : ∀ (T : Finset (Fin n)), i' ∉ T →
            (i ∈ T ↔ (mapT T).symm i' < (mapT T).symm i) := fun T hi'_not ↦ by
          have hm := hmapT_mono T
          constructor
          · intro hiT
            by_contra hnot
            push Not at hnot
            have hle := hm.monotone hnot
            simp only [Equiv.apply_symm_apply, rT, hiT, hi'_not, ↓reduceIte, i'] at hle
            push_cast at hle
            linarith
          · intro hlt_idx
            by_contra hiT
            have hlt_r := hm hlt_idx
            simp only [Equiv.apply_symm_apply, rT, hiT, hi'_not, ↓reduceIte, i'] at hlt_r
            push_cast at hlt_r
            linarith
        rw [hiff T₁ hi'_not1, hiff T₂ hi'_not2, heq]
      · exact ⟨fun h ↦ (hiS' (hT₁ h)).elim, fun h ↦ (hiS' (hT₂ h)).elim⟩
  calc 2 ^ S.card ≤ 2 ^ (2 * S'.card) := Nat.pow_le_pow_right (by omega) hS'_card
    _ = (2 ^ S'.card) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ Z.card ^ 2 := Nat.pow_le_pow_left hpow_le 2

/-- Step 2: `∏ i ∈ S, (G_cnt i + 1) ≤ |Z|`. -/
private theorem prod_singleton_slots_le_card {n : ℕ} {b : Fin n → ℕ}
    (hlo : ∀ i : Fin n, i.1 + 1 ≤ b i) :
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
    let G_cnt (i : Fin n) : ℕ :=
      ((Finset.univ \ S).filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
    let Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
    ∏ i ∈ S, (G_cnt i + 1) ≤ Z.card := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
  set G_cnt : Fin n → ℕ := fun i ↦
    ((Finset.univ \ S).filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
  set Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
  let slots (i : Fin n) : Finset ℕ :=
    if i ∈ S then
      insert i.1 (((Finset.univ \ S).filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).image Fin.val)
    else {i.1}
  have hslots_card : ∀ i : Fin n, (slots i).card = if i ∈ S then G_cnt i + 1 else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [slots, hi, ↓reduceIte]
      have hnotmem : i.1 ∉
          (((Finset.univ \ S).filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).image Fin.val) := by
        intro hmem
        obtain ⟨j, hj, hjval⟩ := Finset.mem_image.mp hmem
        have hji : j = i := Fin.ext hjval
        subst j
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
        exact hj.1 hi
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ Fin.val_injective]
    · simp [slots, hi]
  let F : Finset (Fin n → ℕ) := Fintype.piFinset slots
  have hF_card : F.card = ∏ i ∈ S, (G_cnt i + 1) := by
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin n, (slots i).card
        = ∏ i : Fin n, (if i ∈ S then G_cnt i + 1 else 1) :=
          Finset.prod_congr rfl fun i _ ↦ hslots_card i
      _ = ∏ i ∈ S, (G_cnt i + 1) := by rw [Finset.prod_ite_mem, Finset.univ_inter]
  dsimp only
  rw [← hF_card]
  let rF (f : Fin n → ℕ) (i : Fin n) : ℝ :=
    if i ∈ S then
      (f i : ℝ) +
        (if f i = i.1 then ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ))
         else 1 / 2 + ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ)))
    else (i.1 : ℝ) + 1 / 2
  have hrF_inj : ∀ f : Fin n → ℕ, Function.Injective (rF f) := by
    intro f i j hij
    let scale (x : Fin n) : ℕ :=
      if x ∈ S then
        if f x = x.1 then 2 * (n + 1) * f x + (x.1 + 1)
        else 2 * (n + 1) * f x + (n + 1) + (x.1 + 1)
      else 2 * (n + 1) * x.1 + (n + 1)
    have hscale_eq : ∀ x : Fin n, (scale x : ℝ) = 2 * (n + 1 : ℝ) * rF f x := by
      intro x
      dsimp only [scale, rF]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        by_cases hfx : f x = x.1
        · simp only [hfx, ↓reduceIte]
          have h2 : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
          push_cast
          field_simp [h2]
        · simp only [hfx, ↓reduceIte]
          have h2 : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
          push_cast
          field_simp [h2]
          ring
      · simp only [hx, ↓reduceIte]
        push_cast
        ring
    have hsc : scale i = scale j := by
      have : (scale i : ℝ) = (scale j : ℝ) := by rw [hscale_eq, hscale_eq, hij]
      exact_mod_cast this
    have hmod_eq : scale i % (n + 1) = scale j % (n + 1) := congrArg (· % (n + 1)) hsc
    have hmod_val : ∀ x : Fin n, scale x % (n + 1) = if x ∈ S then x.1 + 1 else 0 := by
      intro x
      dsimp only [scale]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hxlt : x.1 + 1 < n + 1 := Nat.add_lt_add_right x.2 1
        by_cases hfx : f x = x.1
        · simp only [hfx, ↓reduceIte]
          have : 2 * (n + 1) * x.1 + (x.1 + 1) = (n + 1) * (2 * x.1) + (x.1 + 1) := by ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
        · simp only [hfx, ↓reduceIte]
          have : 2 * (n + 1) * f x + (n + 1) + (x.1 + 1) =
              (n + 1) * (2 * f x + 1) + (x.1 + 1) := by ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
      · simp only [hx, ↓reduceIte]
        have : 2 * (n + 1) * x.1 + (n + 1) = (n + 1) * (2 * x.1 + 1) := by ring
        rw [this, Nat.mul_mod_right]
    rw [hmod_val i, hmod_val j] at hmod_eq
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceIte] at hmod_eq
      exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceIte] at hmod_eq; omega
    · simp only [hi, hj, ↓reduceIte] at hmod_eq; omega
    · dsimp only [rF] at hij
      simp only [hi, hj, ↓reduceIte] at hij
      exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  let mapF (f : Fin n → ℕ) : Fin n ≃ Fin n :=
    Classical.choose (exists_sort_fin (hrF_inj f))
  have hmapF_mono : ∀ f, StrictMono (fun k ↦ rF f (mapF f k)) := fun f ↦
    Classical.choose_spec (exists_sort_fin (hrF_inj f))
  refine Finset.card_le_card_of_injOn mapF ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset] at hf
    simp only [Finset.mem_coe, Z, mem_finIntervalLinearizations_iff, realizesFinOrder_iff]
    refine ⟨rF f, fun i ↦ ?_, hmapF_mono f⟩
    have hfi := hf i
    dsimp only [rF]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      simp only [slots, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hfi
      have hfrac_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) := by positivity
      have hfrac_lt : ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : ((i.1 + 1 : ℕ) : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right i.2 1
        linarith
      rcases hfi with hfeq | ⟨j, ⟨hjnot, hij, hjlt⟩, hjeq⟩
      · simp only [hfeq, ↓reduceIte]
        have hbi : (i.1 : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast hlo i
        constructor <;> linarith
      · have hne : f i ≠ i.1 := fun h ↦ hjnot ((Fin.ext (hjeq.trans h) : j = i) ▸ hi)
        simp only [hne, ↓reduceIte]
        have hlo_r : (i.1 : ℝ) ≤ (f i : ℝ) := by exact_mod_cast (hjeq ▸ hij)
        have hhi_r : (f i : ℝ) + 1 ≤ (b i : ℝ) := by
          have : f i + 1 ≤ b i := by rw [← hjeq]; omega
          exact_mod_cast this
        constructor <;> linarith
    · simp only [hi, ↓reduceIte]
      have hbi : (i.1 : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast hlo i
      constructor <;> linarith
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset] at hf₁ hf₂
    funext i
    by_cases hi : i ∈ S
    · have hchar : ∀ (f : Fin n → ℕ), f ∈ F →
          ∀ j : Fin n, j ∉ S → i.1 ≤ j.1 → j.1 < b i →
            ((mapF f).symm j < (mapF f).symm i ↔ j.1 ≤ f i ∧ f i ≠ i.1) := by
        intro f hf j hjS hij hjb
        have hfrac_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) := by positivity
        have hfrac_lt : ((i.1 + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : ((i.1 + 1 : ℕ) : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right i.2 1
          linarith
        have hlt_iff : (mapF f).symm j < (mapF f).symm i ↔ rF f j < rF f i := by
          have hm := hmapF_mono f
          constructor
          · intro h; simpa using hm h
          · intro h
            by_contra hnot; push Not at hnot
            have hle := hm.monotone hnot
            simp only [Equiv.apply_symm_apply] at hle
            linarith
        rw [hlt_iff]
        dsimp only [rF]
        simp only [hi, hjS, ↓reduceIte]
        by_cases hfeq : f i = i.1
        · simp only [hfeq, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false, not_lt]
          have hji_r : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
          linarith
        · simp only [hfeq, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
          constructor
          · intro hlt
            by_contra hgt
            have hge : f i + 1 ≤ j.1 := by omega
            have hge_r : (f i : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hge
            linarith
          · intro hjle
            have hjle_r : (j.1 : ℝ) ≤ (f i : ℝ) := by exact_mod_cast hjle
            linarith
      have h1 := hf₁ i
      have h2 := hf₂ i
      simp only [slots, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1eq | ⟨j₁, ⟨hj1S, hj1lo, hj1hi⟩, hj1eq⟩
      · rcases h2 with h2eq | ⟨j₂, ⟨hj2S, hj2lo, hj2hi⟩, hj2eq⟩
        · exact h1eq.trans h2eq.symm
        · have hj2ne : f₂ i ≠ i.1 := fun h ↦ hj2S ((Fin.ext (hj2eq.trans h) : j₂ = i) ▸ hi)
          have hlt2 : (mapF f₂).symm j₂ < (mapF f₂).symm i :=
            (hchar f₂ (Fintype.mem_piFinset.mpr hf₂) j₂ hj2S hj2lo hj2hi).mpr ⟨hj2eq.le, hj2ne⟩
          rw [← heq] at hlt2
          have := (hchar f₁ (Fintype.mem_piFinset.mpr hf₁) j₂ hj2S hj2lo hj2hi).mp hlt2
          exact (this.2 h1eq).elim
      · rcases h2 with h2eq | ⟨j₂, ⟨hj2S, hj2lo, hj2hi⟩, hj2eq⟩
        · have hj1ne : f₁ i ≠ i.1 := fun h ↦ hj1S ((Fin.ext (hj1eq.trans h) : j₁ = i) ▸ hi)
          have hlt1 : (mapF f₁).symm j₁ < (mapF f₁).symm i :=
            (hchar f₁ (Fintype.mem_piFinset.mpr hf₁) j₁ hj1S hj1lo hj1hi).mpr ⟨hj1eq.le, hj1ne⟩
          rw [heq] at hlt1
          have := (hchar f₂ (Fintype.mem_piFinset.mpr hf₂) j₁ hj1S hj1lo hj1hi).mp hlt1
          exact (this.2 h2eq).elim
        · have hj1ne : f₁ i ≠ i.1 := fun h ↦ hj1S ((Fin.ext (hj1eq.trans h) : j₁ = i) ▸ hi)
          have hj2ne : f₂ i ≠ i.1 := fun h ↦ hj2S ((Fin.ext (hj2eq.trans h) : j₂ = i) ▸ hi)
          have hlt1 : (mapF f₁).symm j₁ < (mapF f₁).symm i :=
            (hchar f₁ (Fintype.mem_piFinset.mpr hf₁) j₁ hj1S hj1lo hj1hi).mpr ⟨hj1eq.le, hj1ne⟩
          rw [heq] at hlt1
          have h1le2 : j₁.1 ≤ f₂ i :=
            ((hchar f₂ (Fintype.mem_piFinset.mpr hf₂) j₁ hj1S hj1lo hj1hi).mp hlt1).1
          have hlt2 : (mapF f₂).symm j₂ < (mapF f₂).symm i :=
            (hchar f₂ (Fintype.mem_piFinset.mpr hf₂) j₂ hj2S hj2lo hj2hi).mpr ⟨hj2eq.le, hj2ne⟩
          rw [← heq] at hlt2
          have h2le1 : j₂.1 ≤ f₁ i :=
            ((hchar f₁ (Fintype.mem_piFinset.mpr hf₁) j₂ hj2S hj2lo hj2hi).mp hlt2).1
          omega
    · have h1 := hf₁ i
      have h2 := hf₂ i
      simp only [slots, hi, ↓reduceIte, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm

/-- Step 3: compressing to `S`, `∏ i ∈ S, A i ≤ |Z| * exp |S|`. -/
private theorem prod_long_overlap_le_card_mul_exp {n : ℕ} {b : Fin n → ℕ}
    (hlo : ∀ i : Fin n, i.1 + 1 ≤ b i) :
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
    let A (i : Fin n) : ℕ := (S.filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
    let Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
    ((∏ i ∈ S, A i : ℕ) : ℝ) ≤ (Z.card : ℝ) * Real.exp (S.card : ℝ) := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
  set A : Fin n → ℕ := fun i ↦ (S.filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
  set Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
  set m := S.card
  let eS : Fin m ≃o S := S.orderIsoOfFin rfl
  let aS : Fin m → ℕ := fun q ↦ q.1
  let bS : Fin m → ℕ := fun q ↦ q.1 + A (eS q).1
  have hA_pos : ∀ q : Fin m, 1 ≤ A (eS q).1 := fun q ↦ by
    refine Finset.card_pos.mpr ⟨(eS q).1, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨(eS q).2, le_rfl, by have := hlo (eS q).1; omega⟩
  have hA_char : ∀ q : Fin m,
      (Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 ∧ (eS p).1.1 < b (eS q).1) =
        Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 ∧ p.1 < bS q := by
    intro q
    let L := Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 ∧ (eS p).1.1 < b (eS q).1
    have hL_card : L.card = A (eS q).1 := by
      refine Finset.card_bij (fun p _ ↦ (eS p).1) ?_ ?_ ?_
      · intro p hp
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hqp : (eS q).1.1 ≤ (eS p).1.1 := eS.monotone (Fin.mk_le_mk.mpr hp.1)
        exact Finset.mem_filter.mpr ⟨(eS p).2, hqp, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact eS.injective (Subtype.ext h)
      · intro j hj
        simp only [Finset.mem_filter] at hj
        refine ⟨eS.symm ⟨j, hj.1⟩, ?_, by simp⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
        refine ⟨?_, hj.2.2⟩
        have hle : (eS q : S) ≤ ⟨j, hj.1⟩ := hj.2.1
        have hle' := eS.symm.monotone hle
        simpa using hle'
    have hL_down : ∀ p₁ p₂ : Fin m, q.1 ≤ p₁.1 → p₁.1 ≤ p₂.1 → p₂ ∈ L → p₁ ∈ L := by
      intro p₁ p₂ hqp₁ hp₁₂ hp₂
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂ ⊢
      have hmono : (eS p₁).1.1 ≤ (eS p₂).1.1 := eS.monotone (Fin.mk_le_mk.mpr hp₁₂)
      exact ⟨hqp₁, lt_of_le_of_lt hmono hp₂.2⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hpL : p ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      refine ⟨hp.1, ?_⟩
      have hsub : (Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 ≤ p.1) ⊆ L := fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact hL_down r p hr.1 hr.2 hpL
      have hcard_int : (Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 ≤ p.1).card =
          p.1 + 1 - q.1 := by
        have hbij : (Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 ≤ p.1).card =
            (Finset.Ico q.1 (p.1 + 1)).card := by
          refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_Ico.mpr ⟨hr.1, by omega⟩
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro t ht
            rw [Finset.mem_Ico] at ht
            refine ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1,
              show t ≤ p.1 by omega⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hle_c := Finset.card_le_card hsub
      rw [hcard_int, hL_card] at hle_c
      dsimp only [bS]
      omega
    · rintro ⟨hqp, hp_lt⟩
      refine ⟨hqp, ?_⟩
      by_contra hnot
      have hsub : L ⊆ Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 < p.1 := by
        intro r hr
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        refine ⟨hr.1, ?_⟩
        by_contra hge
        have hp_in : p ∈ L :=
          hL_down p r hqp (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        exact hnot (Finset.mem_filter.mp hp_in).2.2
      have hcard_int : (Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 < p.1).card =
          p.1 - q.1 := by
        have hbij : (Finset.univ.filter fun r : Fin m ↦ q.1 ≤ r.1 ∧ r.1 < p.1).card =
            (Finset.Ico q.1 p.1).card := by
          refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_Ico.mpr hr
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro t ht
            rw [Finset.mem_Ico] at ht
            refine ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hle_c := Finset.card_le_card hsub
      rw [hL_card, hcard_int] at hle_c
      dsimp only [bS] at hp_lt
      omega
  have hbS_le : ∀ q : Fin m, bS q ≤ m := fun q ↦ by
    have hsub : (Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 ∧ (eS p).1.1 < b (eS q).1) ⊆
        Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 := fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
    have hcard_tail : (Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1).card = m - q.1 := by
      have hbij : (Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1).card =
          (Finset.Ico q.1 m).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_Ico.mpr ⟨hp, p.2⟩
        · intro p₁ _ p₂ _ h; exact Fin.ext h
        · intro t ht
          rw [Finset.mem_Ico] at ht
          exact ⟨⟨t, ht.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hL_card : (Finset.univ.filter fun p : Fin m ↦ q.1 ≤ p.1 ∧ (eS p).1.1 < b (eS q).1).card =
        A (eS q).1 := by
      refine Finset.card_bij (fun p _ ↦ (eS p).1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.mpr ⟨(eS p).2, eS.monotone (Fin.mk_le_mk.mpr hp.1), hp.2⟩
      · intro p₁ _ p₂ _ h; exact eS.injective (Subtype.ext h)
      · intro j hj
        simp only [Finset.mem_filter] at hj
        refine ⟨eS.symm ⟨j, hj.1⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
        exact ⟨by simpa using eS.symm.monotone (show (eS q : S) ≤ ⟨j, hj.1⟩ from hj.2.1), hj.2.2⟩
    have hle := Finset.card_le_card hsub
    rw [hL_card, hcard_tail] at hle
    dsimp only [bS]; omega
  -- Apply Repaired Lemma `\ref{lemm:intervals_to_linearizations}` to `(aS, bS)`.
  have hrep := (intervals_to_linearizations_repaired (a := aS) (b := bS)
    (fun q ↦ by dsimp only [aS, bS]; have := hA_pos q; omega)
    (c := 0) (fun _ ↦ Nat.zero_le _) (fun q ↦ by simpa using hbS_le q)).1
  have hprod_eq : ∏ q : Fin m, (bS q - aS q) = ∏ i ∈ S, A i := by
    have h1 : ∀ q : Fin m, bS q - aS q = A (eS q).1 := fun q ↦ by dsimp only [aS, bS]; omega
    simp only [h1]
    exact Finset.prod_bij (fun q _ ↦ (eS q).1) (fun q _ ↦ (eS q).2)
      (fun q₁ _ q₂ _ h ↦ eS.injective (Subtype.ext h))
      (fun i hi ↦ ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  rw [hprod_eq, ← card_finIntervalLinearizations_eq] at hrep
  set ZS := finIntervalLinearizations (fun q : Fin m ↦ (aS q : ℝ)) (fun q : Fin m ↦ (bS q : ℝ))
  have hZS_le_Z : ZS.card ≤ Z.card := by
    have hext : ∀ σ ∈ ZS,
        ∃ r : Fin n → ℝ,
          (∀ i : Fin n, (i.1 : ℝ) ≤ r i ∧ r i ≤ (b i : ℝ)) ∧
          Function.Injective r ∧
          StrictMono (fun k : Fin m ↦ r (eS (σ k)).1) := by
      intro σ hσ
      rw [mem_finIntervalLinearizations_iff, realizesFinOrder_iff] at hσ
      obtain ⟨ρ, hρ_bd, hρ_mono⟩ := hσ
      let M (k : Fin m) : ℕ :=
        (Finset.univ.filter fun j : Fin m ↦ j ≤ k).sup'
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ (fun j ↦ (eS (σ j)).1.1)
      have hM_ge : ∀ k : Fin m, (eS (σ k)).1.1 ≤ M k := fun k ↦
        Finset.le_sup' (s := Finset.univ.filter fun j : Fin m ↦ j ≤ k)
          (f := fun j : Fin m ↦ (eS (σ j)).1.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
      have hM_mono : Monotone M := fun k₁ k₂ hk ↦ by
        refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hjk : j ≤ k₂ := (Finset.mem_filter.mp hj).2.trans hk
        exact Finset.le_sup' (s := Finset.univ.filter fun j : Fin m ↦ j ≤ k₂)
          (f := fun j : Fin m ↦ (eS (σ j)).1.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      have hM_lt : ∀ k : Fin m, M k < b (eS (σ k)).1 := fun k ↦ by
        obtain ⟨j, hj, hMj⟩ := Finset.exists_mem_eq_sup'
          (s := Finset.univ.filter fun j : Fin m ↦ j ≤ k)
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ (fun j : Fin m ↦ (eS (σ j)).1.1)
        change M k = (eS (σ j)).1.1 at hMj
        rw [hMj]
        have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
        by_cases hcmp : (σ j).1 ≤ (σ k).1
        · have hle : (eS (σ j)).1.1 ≤ (eS (σ k)).1.1 := eS.monotone (Fin.mk_le_mk.mpr hcmp)
          have hlt := hlo (eS (σ k)).1
          omega
        · have hlt_jk : j < k := lt_of_le_of_ne hjk fun h ↦ by subst h; omega
          have hρ_lt : ρ (σ j) < ρ (σ k) := hρ_mono hlt_jk
          have h1 : ((σ j).1 : ℝ) ≤ ρ (σ j) := (hρ_bd (σ j)).1
          have h2 : ρ (σ k) ≤ (bS (σ k) : ℝ) := (hρ_bd (σ k)).2
          have hlt_bS : (σ j).1 < bS (σ k) := by
            exact_mod_cast (by linarith : ((σ j).1 : ℝ) < (bS (σ k) : ℝ))
          have hmem : σ j ∈ Finset.univ.filter fun p : Fin m ↦ (σ k).1 ≤ p.1 ∧ p.1 < bS (σ k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt_bS⟩
          rw [← hA_char (σ k)] at hmem
          exact (Finset.mem_filter.mp hmem).2.2
      let r : Fin n → ℝ := fun i ↦
        if hi : i ∈ S then
          let k : Fin m := σ.symm (eS.symm ⟨i, hi⟩)
          (M k : ℝ) + ((k.1 + 1 : ℕ) : ℝ) / (2 * (m + 1 : ℝ))
        else (i.1 : ℝ) + 2 / 3
      have hfrac_pos : ∀ k : Fin m, (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / (2 * (m + 1 : ℝ)) :=
        fun _ ↦ by positivity
      have hfrac_lt : ∀ k : Fin m, ((k.1 + 1 : ℕ) : ℝ) / (2 * (m + 1 : ℝ)) < 1 / 2 := fun k ↦ by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : ((k.1 + 1 : ℕ) : ℝ) < (m + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right k.2 1
        linarith
      have hr_bd : ∀ i : Fin n, (i.1 : ℝ) ≤ r i ∧ r i ≤ (b i : ℝ) := fun i ↦ by
        dsimp only [r]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          set k := σ.symm (eS.symm ⟨i, hi⟩)
          have hik : (eS (σ k)).1 = i := by simp [k]
          have h1 : (i.1 : ℝ) ≤ (M k : ℝ) := by
            have := hM_ge k; rw [hik] at this; exact_mod_cast this
          have h2 : (M k : ℝ) + 1 ≤ (b i : ℝ) := by
            have := hM_lt k; rw [hik] at this; exact_mod_cast (by omega : M k + 1 ≤ b i)
          have hp := hfrac_pos k
          have hl := hfrac_lt k
          constructor <;> linarith
        · simp only [hi, ↓reduceDIte]
          have hbi : (i.1 : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast hlo i
          constructor <;> linarith
      have hr_mono : StrictMono (fun k : Fin m ↦ r (eS (σ k)).1) := fun k₁ k₂ hlt ↦ by
        have hmem1 : (eS (σ k₁)).1 ∈ S := (eS (σ k₁)).2
        have hmem2 : (eS (σ k₂)).1 ∈ S := (eS (σ k₂)).2
        dsimp only [r]
        simp only [hmem1, hmem2, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply,
          Equiv.symm_apply_apply]
        have hMle : (M k₁ : ℝ) ≤ (M k₂ : ℝ) := by exact_mod_cast hM_mono hlt.le
        have hflt : ((k₁.1 + 1 : ℕ) : ℝ) / (2 * (m + 1 : ℝ)) <
            ((k₂.1 + 1 : ℕ) : ℝ) / (2 * (m + 1 : ℝ)) := by
          apply div_lt_div_of_pos_right _ (by positivity)
          exact_mod_cast Nat.add_lt_add_right hlt 1
        linarith
      have hr_inj : Function.Injective r := by
        intro i j hij
        dsimp only [r] at hij
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp only [hi, hj, ↓reduceDIte] at hij
          set k₁ := σ.symm (eS.symm ⟨i, hi⟩)
          set k₂ := σ.symm (eS.symm ⟨j, hj⟩)
          have hkeq : k₁ = k₂ := by
            apply hr_mono.injective
            have h1 : (eS (σ k₁)).1 = i := by simp [k₁]
            have h2 : (eS (σ k₂)).1 = j := by simp [k₂]
            dsimp only [r]
            simp only [h1, h2, hi, hj, ↓reduceDIte]
            exact hij
          have he := congrArg (fun k ↦ (eS (σ k)).1) hkeq
          simpa [k₁, k₂] using he
        · simp only [hi, hj, ↓reduceDIte] at hij
          set k₁ := σ.symm (eS.symm ⟨i, hi⟩)
          have hp := hfrac_pos k₁
          have hl := hfrac_lt k₁
          by_cases hcmp : M k₁ ≤ j.1
          · have : (M k₁ : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hcmp
            linarith
          · have : (j.1 : ℝ) + 1 ≤ (M k₁ : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ M k₁)
            linarith
        · simp only [hi, hj, ↓reduceDIte] at hij
          set k₂ := σ.symm (eS.symm ⟨j, hj⟩)
          have hp := hfrac_pos k₂
          have hl := hfrac_lt k₂
          by_cases hcmp : M k₂ ≤ i.1
          · have : (M k₂ : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hcmp
            linarith
          · have : (i.1 : ℝ) + 1 ≤ (M k₂ : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ M k₂)
            linarith
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
      exact ⟨r, hr_bd, hr_inj, hr_mono⟩
    have hΨ_ex : ∀ σ ∈ ZS,
        ∃ L : Fin n ≃ Fin n, L ∈ Z ∧ StrictMono (fun k : Fin m ↦ L.symm (eS (σ k)).1) := by
      intro σ hσ
      obtain ⟨r, hr_bd, hr_inj, hr_mono⟩ := hext σ hσ
      obtain ⟨L, hL_mono⟩ := exists_sort_fin hr_inj
      refine ⟨L, (mem_finIntervalLinearizations_iff _ _ L).mpr
        (realizesFinOrder_iff.mpr ⟨r, hr_bd, hL_mono⟩),
        fun k₁ k₂ hlt ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hle := hL_mono.monotone hnot
      simp only [Equiv.apply_symm_apply] at hle
      exact (not_le_of_gt (hr_mono hlt)) hle
    let Ψ (σ : Fin m ≃ Fin m) : Fin n ≃ Fin n :=
      if hσ : σ ∈ ZS then Classical.choose (hΨ_ex σ hσ) else Equiv.refl _
    refine Finset.card_le_card_of_injOn Ψ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe] at hσ ⊢
      simp only [Ψ, hσ, ↓reduceDIte]
      exact (Classical.choose_spec (hΨ_ex σ hσ)).1
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      simp only [Finset.mem_coe] at hσ₁ hσ₂
      have hm1 : StrictMono (fun k : Fin m ↦ (Ψ σ₁).symm (eS (σ₁ k)).1) := by
        simp only [Ψ, hσ₁, ↓reduceDIte]; exact (Classical.choose_spec (hΨ_ex σ₁ hσ₁)).2
      have hm2 : StrictMono (fun k : Fin m ↦ (Ψ σ₂).symm (eS (σ₂ k)).1) := by
        simp only [Ψ, hσ₂, ↓reduceDIte]; exact (Classical.choose_spec (hΨ_ex σ₂ hσ₂)).2
      rw [heq] at hm1
      have hcomp : StrictMono (σ₁.trans σ₂.symm) := fun a b hab ↦ by
        by_contra hnot; push Not at hnot
        have hle := hm2.monotone hnot
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hle
        exact (not_le_of_gt (hm1 hab)) hle
      apply Equiv.ext
      intro k
      have hid := strictMono_fin_eq_id hcomp k
      have := congrArg σ₂ hid
      simpa using this
  have hZS_le_ZR : (ZS.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZS_le_Z
  exact hrep.trans (mul_le_mul_of_nonneg_right hZS_le_ZR (Real.exp_pos _).le)

/-- Pure interval version of Lemma `\ref{lemm:intervals_to_linearizations_better}`
(`main.tex:601-606`): for `n` integer intervals `[i, b i] ⊆ [0, n]` with `i < b i`,
`∏ i, (b i - i) ≤ |Z|^6`. -/
theorem prod_shifted_intervals_le_card_pow_six {n : ℕ} {b : Fin n → ℕ}
    (hlo : ∀ i : Fin n, i.1 + 1 ≤ b i) (hhi : ∀ i : Fin n, b i ≤ n) :
    ∏ i : Fin n, (b i - i.1) ≤
      (intervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ))
        (fun i : Fin n ↦ (b i : ℝ))).card ^ 6 := by
  classical
  rw [← card_finIntervalLinearizations_eq]
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 + 2 ≤ b i
  set A : Fin n → ℕ := fun i ↦ (S.filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
  set G_cnt : Fin n → ℕ := fun i ↦
    ((Finset.univ \ S).filter fun j ↦ i.1 ≤ j.1 ∧ j.1 < b i).card
  set Z := finIntervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
  have hprod_S : ∏ i : Fin n, (b i - i.1) = ∏ i ∈ S, (b i - i.1) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    intro i _ hiS
    have hnot : ¬ (i.1 + 2 ≤ b i) := fun h ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hlo i
    omega
  have hlen_split : ∀ i ∈ S, b i - i.1 ≤ A i * (G_cnt i + 1) := by
    intro i hiS
    have hbi_le : b i ≤ n := hhi i
    have hbi_lo : i.1 + 2 ≤ b i := (Finset.mem_filter.mp hiS).2
    have htot : (Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 < b i).card = b i - i.1 := by
      have hbij : (Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 < b i).card =
          (Finset.Ico i.1 (b i)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro t ht
          rw [Finset.mem_Ico] at ht
          exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hsum : A i + G_cnt i = b i - i.1 := by
      rw [← htot, ← Finset.card_union_of_disjoint]
      · congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
        exact h2.1.2 h1.1
    have hA_pos : 1 ≤ A i := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, le_rfl, by omega⟩⟩
    nlinarith
  have hprod_le_AG : ∏ i : Fin n, (b i - i.1) ≤ (∏ i ∈ S, A i) * (∏ i ∈ S, (G_cnt i + 1)) := by
    rw [hprod_S, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i hi ↦ hlen_split i hi
  have hstep1 := two_pow_card_long_le_sq hlo hhi
  have hstep2 := prod_singleton_slots_le_card hlo
  have hstep3 := prod_long_overlap_le_card_mul_exp hlo
  have hexp_le : Real.exp (S.card : ℝ) ≤ (Z.card : ℝ) ^ 4 := by
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp (S.card : ℝ) = (Real.exp 1) ^ S.card := by
      rw [← Real.exp_nat_mul, mul_one]
    have h2 : (Real.exp 1) ^ S.card ≤ (4 : ℝ) ^ S.card :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he4 _
    have h3 : (4 : ℝ) ^ S.card = ((2 ^ S.card : ℕ) : ℝ) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h4 : ((2 ^ S.card : ℕ) : ℝ) ^ 2 ≤ ((Z.card ^ 2 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hstep1) 2
    have h5 : ((Z.card ^ 2 : ℕ) : ℝ) ^ 2 = (Z.card : ℝ) ^ 4 := by push_cast; ring
    linarith
  have hA_le_R : ((∏ i ∈ S, A i : ℕ) : ℝ) ≤ (Z.card : ℝ) ^ 5 := by
    calc ((∏ i ∈ S, A i : ℕ) : ℝ)
        ≤ (Z.card : ℝ) * Real.exp (S.card : ℝ) := hstep3
      _ ≤ (Z.card : ℝ) * (Z.card : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ = (Z.card : ℝ) ^ 5 := by ring
  have hA_le : ∏ i ∈ S, A i ≤ Z.card ^ 5 := by exact_mod_cast hA_le_R
  calc ∏ i : Fin n, (b i - i.1)
      ≤ (∏ i ∈ S, A i) * (∏ i ∈ S, (G_cnt i + 1)) := hprod_le_AG
    _ ≤ Z.card ^ 5 * Z.card := Nat.mul_le_mul hA_le hstep2
    _ = Z.card ^ 6 := by ring

/-- Lemma `\ref{lemm:intervals_to_linearizations_better}` (`main.tex:601-606`):
for Dijkstra's timestamp intervals `[a_v, b_v]` on `(G, w, s)`:
1. `∏_{v ≠ s} (b_v - a_v) ≤ ℓ(G, s)^6`,
2. `∑_{v ≠ s} log₂(b_v - a_v) ≤ 6 * log₂ ℓ(G, s)`,
3. `∑_{v ≠ s} Nat.log 2 (b_v - a_v) ≤ 11 * Nat.log 2 ℓ(G, s)` (exact `0` when `ℓ(G, s) = 1`). -/
theorem intervals_to_linearizations_better {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) :
    let res := dijkstraRun G w s
    (∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v)) ≤
      numLinearizations G s ^ 6 ∧
    (∑ v ∈ Finset.univ.erase s,
      Real.logb 2 ((res.popTimeVal v - res.pushTimeVal v : ℕ) : ℝ)) ≤
      6 * Real.logb 2 (numLinearizations G s : ℝ) ∧
    (∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v)) ≤
      11 * Nat.log 2 (numLinearizations G s) := by
  classical
  set res := dijkstraRun G w s
  obtain ⟨_, _, _, _, _, _, _, _, hts, hinj, _⟩ := dijkstraRun_correct G hw hreach
  set n := Fintype.card {v : V // v ≠ s}
  have hcardV : n + 1 = Fintype.card V := by
    have h1 : n = (Finset.univ.erase s).card := by
      dsimp only [n]
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    have h2 : (Finset.univ.erase s).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have ha_bounds : ∀ v : {v : V // v ≠ s},
      1 ≤ res.pushTimeVal v.1 ∧ res.pushTimeVal v.1 < res.popTimeVal v.1 ∧
        res.popTimeVal v.1 ≤ n + 1 := fun v ↦ by
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hts v.1 v.2
    rw [DijkstraState.pushTimeVal_eq, DijkstraState.popTimeVal_eq, ha, hb]
    simp only [Option.getD_some]
    exact ⟨h1, h2, by omega⟩
  let toIdx : {v : V // v ≠ s} → Fin n := fun v ↦
    ⟨res.pushTimeVal v.1 - 1, by have := ha_bounds v; omega⟩
  have htoIdx_inj : Function.Injective toIdx := by
    intro u v huv
    have hval : res.pushTimeVal u.1 - 1 = res.pushTimeVal v.1 - 1 := congrArg Fin.val huv
    obtain ⟨au, _, hau, _, h1u, _, _⟩ := hts u.1 u.2
    obtain ⟨av, _, hav, _, h1v, _, _⟩ := hts v.1 v.2
    have hau' : res.pushTimeVal u.1 = au := by rw [DijkstraState.pushTimeVal_eq, hau]; rfl
    have hav' : res.pushTimeVal v.1 = av := by rw [DijkstraState.pushTimeVal_eq, hav]; rfl
    have haeq : au = av := by omega
    exact Subtype.ext (hinj u.1 v.1 au hau (haeq ▸ hav))
  let toIdxEquiv : {v : V // v ≠ s} ≃ Fin n :=
    Equiv.ofBijective toIdx ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨htoIdx_inj, by simp [n]⟩)
  let e : Fin n ≃ {v : V // v ≠ s} := toIdxEquiv.symm
  have he_push : ∀ i : Fin n, res.pushTimeVal (e i).1 = i.1 + 1 := fun i ↦ by
    have h1 : toIdx (e i) = i := toIdxEquiv.apply_symm_apply i
    have h2 : res.pushTimeVal (e i).1 - 1 = i.1 := congrArg Fin.val h1
    have := (ha_bounds (e i)).1
    omega
  let b : Fin n → ℕ := fun i ↦ res.popTimeVal (e i).1 - 1
  have hb_lo : ∀ i : Fin n, i.1 + 1 ≤ b i := fun i ↦ by
    dsimp only [b]; have h1 := ha_bounds (e i); have h2 := he_push i; omega
  have hb_hi : ∀ i : Fin n, b i ≤ n := fun i ↦ by
    dsimp only [b]; have h1 := ha_bounds (e i); omega
  have hdiff_eq : ∀ i : Fin n, b i - i.1 = res.popTimeVal (e i).1 - res.pushTimeVal (e i).1 :=
    fun i ↦ by dsimp only [b]; have h1 := ha_bounds (e i); have h2 := he_push i; omega
  have hprod6 := prod_shifted_intervals_le_card_pow_six hb_lo hb_hi
  have hZ_eq :
      (intervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ)) (fun i : Fin n ↦ (b i : ℝ))).card =
      (intervalLinearizations
        (fun v : {v : V // v ≠ s} ↦ (res.pushTimeVal v.1 : ℝ))
        (fun v : {v : V // v ≠ s} ↦ (res.popTimeVal v.1 : ℝ))).card := by
    have h := card_intervalLinearizations_reindex e 1
      (fun v : {v : V // v ≠ s} ↦ (res.pushTimeVal v.1 : ℝ))
      (fun v : {v : V // v ≠ s} ↦ (res.popTimeVal v.1 : ℝ))
    have ha_fn : (fun i : Fin n ↦ (res.pushTimeVal (e i).1 : ℝ) - 1) =
        fun i : Fin n ↦ (i.1 : ℝ) := by
      funext i; rw [he_push i]; push_cast; ring
    have hb_fn : (fun i : Fin n ↦ (res.popTimeVal (e i).1 : ℝ) - 1) =
        fun i : Fin n ↦ (b i : ℝ) := by
      funext i
      have h1 : 1 ≤ res.popTimeVal (e i).1 := by have := ha_bounds (e i); omega
      dsimp only [b]
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [ha_fn, hb_fn] at h
    exact h
  have hZ_le_ell : (intervalLinearizations (fun i : Fin n ↦ (i.1 : ℝ))
      (fun i : Fin n ↦ (b i : ℝ))).card ≤ numLinearizations G s := by
    rw [hZ_eq]
    exact card_dijkstra_intervalLinearizations_le G hw hreach
  have hprod_bij : ∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) =
      ∏ i : Fin n, (b i - i.1) := by
    symm
    refine Finset.prod_bij (fun i _ ↦ (e i).1)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨(e i).2, Finset.mem_univ _⟩)
      (fun i j _ _ h ↦ e.injective (Subtype.ext h))
      (fun v hv ↦ ⟨e.symm ⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ hdiff_eq i)
  have hprod_ell : ∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) ≤
      numLinearizations G s ^ 6 := by
    rw [hprod_bij]
    exact hprod6.trans (Nat.pow_le_pow_left hZ_le_ell 6)
  have hterm_pos : ∀ v ∈ Finset.univ.erase s,
      (0 : ℝ) < ((res.popTimeVal v - res.pushTimeVal v : ℕ) : ℝ) := fun v hv ↦ by
    have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
    have hb := ha_bounds ⟨v, hvs⟩
    dsimp only at hb
    exact_mod_cast (by omega : 0 < res.popTimeVal v - res.pushTimeVal v)
  have hprod_pos : (0 : ℝ) <
      ((∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos hterm_pos
  have hreal_bound :
      (∑ v ∈ Finset.univ.erase s,
        Real.logb 2 ((res.popTimeVal v - res.pushTimeVal v : ℕ) : ℝ)) ≤
        6 * Real.logb 2 (numLinearizations G s : ℝ) := by
    have hsum_eq : (∑ v ∈ Finset.univ.erase s,
        Real.logb 2 ((res.popTimeVal v - res.pushTimeVal v : ℕ) : ℝ)) =
        Real.logb 2
          ((∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) : ℕ) : ℝ) := by
      simp only [Real.logb, ← Finset.sum_div, Nat.cast_prod]
      rw [Real.log_prod (fun v hv ↦ ne_of_gt (hterm_pos v hv))]
    rw [hsum_eq]
    have hle_r : ((∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) : ℕ) : ℝ) ≤
        (numLinearizations G s : ℝ) ^ 6 := by exact_mod_cast hprod_ell
    calc Real.logb 2
          ((∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) : ℕ) : ℝ)
        ≤ Real.logb 2 ((numLinearizations G s : ℝ) ^ 6) :=
          Real.logb_le_logb_of_le (by norm_num) hprod_pos hle_r
      _ = 6 * Real.logb 2 (numLinearizations G s : ℝ) := by rw [Real.logb_pow]; norm_num
  have hnat_bound :
      (∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v)) ≤
        11 * Nat.log 2 (numLinearizations G s) := by
    have hpow_sum : 2 ^ (∑ v ∈ Finset.univ.erase s,
        Nat.log 2 (res.popTimeVal v - res.pushTimeVal v)) ≤ numLinearizations G s ^ 6 := by
      calc 2 ^ (∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v))
          = ∏ v ∈ Finset.univ.erase s, 2 ^ (Nat.log 2 (res.popTimeVal v - res.pushTimeVal v)) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ v ∈ Finset.univ.erase s, (res.popTimeVal v - res.pushTimeVal v) := by
            refine Finset.prod_le_prod fun v hv ↦ ?_
            have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
            have hb := ha_bounds ⟨v, hvs⟩
            dsimp only at hb
            exact Nat.pow_log_le_self 2 (by omega)
        _ ≤ numLinearizations G s ^ 6 := hprod_ell
    set S_log := ∑ v ∈ Finset.univ.erase s, Nat.log 2 (res.popTimeVal v - res.pushTimeVal v)
    have hell_ge1 : 1 ≤ numLinearizations G s := numLinearizations_pos G hreach
    by_cases hell1 : numLinearizations G s = 1
    · rw [hell1] at hpow_sum ⊢
      have hS0 : S_log = 0 := by
        by_contra hne
        have : 2 ≤ 2 ^ S_log := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ S_log := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hS0]
    · have hell_ge2 : 2 ≤ numLinearizations G s := by omega
      have hlog_ge1 : 1 ≤ Nat.log 2 (numLinearizations G s) :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hell_ge2)
      have hlt_pow : numLinearizations G s < 2 ^ (Nat.log 2 (numLinearizations G s) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) _
      have hlt6 : numLinearizations G s ^ 6 <
          2 ^ (6 * (Nat.log 2 (numLinearizations G s) + 1)) := by
        calc numLinearizations G s ^ 6
            < (2 ^ (Nat.log 2 (numLinearizations G s) + 1)) ^ 6 :=
              Nat.pow_lt_pow_left hlt_pow (by omega)
          _ = 2 ^ (6 * (Nat.log 2 (numLinearizations G s) + 1)) := by rw [← pow_mul, mul_comm]
      have hpow_lt : 2 ^ S_log < 2 ^ (6 * (Nat.log 2 (numLinearizations G s) + 1)) :=
        lt_of_le_of_lt hpow_sum hlt6
      have hS_lt : S_log < 6 * (Nat.log 2 (numLinearizations G s) + 1) :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      omega
  exact ⟨hprod_ell, hreal_bound, hnat_bound⟩

end IntervalsToLinearizationsBetter

end Papers.arxiv_2504_17327
