module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Reflection Principle, Binomial Bounds, and Refutations of Theorems 3–6

This module formalizes the Désiré André reflection principle (Section 6.2) for nearest-neighbor
symmetric lattice walks (`dyckWalk` and `motzkinWalk`), proves exact binomial formulas and
elementary binomial-ratio bounds, and establishes standard-Lean-axioms refutations of the
literal statements of Theorems 3, 4, 5, and 6 of Pierre Nicodème, *Bounded Discrete Bridges*
(`arXiv:2506.02982v3`).
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Finset Filter

/-! ### Section 1: Désiré André Reflection Principle and Exact Counts -/

/-- Total weight of `n`-step paths of `W` ending at integer altitude `m`. -/
noncomputable def walkTargetCount (W : DirectedWalk) (n : ℕ) (m : ℤ) : ℚ :=
  ∑ s : Fin n → W.jumpRange,
    @ite _ (partialSum s (Fin.last n) = m) (Classical.propDecidable _) (W.walkWeight s) 0

lemma walkTargetCount_def (W : DirectedWalk) (n : ℕ) (m : ℤ) :
    walkTargetCount W n m =
      ∑ s : Fin n → W.jumpRange,
        @ite _ (partialSum s (Fin.last n) = m) (Classical.propDecidable _) (W.walkWeight s) 0 := by
  unfold walkTargetCount; rfl

lemma walkTargetCount_zero_eq_unboundedBridgeCount (W : DirectedWalk) (n : ℕ) :
    walkTargetCount W n 0 = W.unboundedBridgeCount n := by
  rw [walkTargetCount_def, W.unboundedBridgeCount_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : partialSum s (Fin.last n) = 0 <;> simp [isBridge_iff, h]

/-- Floor invariance of `bridgeExceedingCount`: since path altitudes are integers, exceeding
`h ≥ 0` is equivalent to exceeding `⌊h⌋`. -/
theorem DirectedWalk.bridgeExceedingCount_floor (W : DirectedWalk) (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    W.bridgeExceedingCount h n = W.bridgeExceedingCount (Nat.floor h : ℝ) n := by
  rw [W.bridgeExceedingCount_def, W.bridgeExceedingCount_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (IsBridge s ∧ ExceedsHeight h s) ↔
      (IsBridge s ∧ ExceedsHeight (Nat.floor h : ℝ) s) := by
    refine and_congr_right fun _ => ?_
    simp only [exceedsHeight_iff]
    refine exists_congr fun k => ⟨fun hk => lt_of_le_of_lt (Nat.floor_le hh) hk, fun hk => ?_⟩
    have hlt : (Nat.floor h : ℤ) < partialSum s k := by exact_mod_cast hk
    have hle : (Nat.floor h : ℝ) + 1 ≤ (partialSum s k : ℝ) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one h]
  by_cases h1 : IsBridge s ∧ ExceedsHeight h s
  · have h2 := heq.mp h1; simp [h1, h2]
  · have h2 : ¬ (IsBridge s ∧ ExceedsHeight (Nat.floor h : ℝ) s) := fun h' => h1 (heq.mpr h')
    simp [h1, h2]

/-- Floor invariance of `motzkinWalk.bridgeExceedingCount` for nonnegative barriers. -/
theorem motzkin_bridgeExceedingCount_floor (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    motzkinWalk.bridgeExceedingCount h n =
      motzkinWalk.bridgeExceedingCount (Nat.floor h : ℝ) n :=
  motzkinWalk.bridgeExceedingCount_floor h hh n

/-- Floor invariance of `dyckWalk.bridgeExceedingCount` for nonnegative barriers. -/
theorem dyck_bridgeExceedingCount_floor (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    dyckWalk.bridgeExceedingCount h n =
      dyckWalk.bridgeExceedingCount (Nat.floor h : ℝ) n :=
  dyckWalk.bridgeExceedingCount_floor h hh n

private lemma sum_pm_one {α : Type*} (A : Finset α) (f : α → ℤ)
    (hf : ∀ i ∈ A, f i = -1 ∨ f i = 1) :
    (∑ i ∈ A, f i) = 2 * ((A.filter (fun i => f i = 1)).card : ℤ) - (A.card : ℤ) := by
  classical
  have hsp := (Finset.sum_filter_add_sum_filter_not A (fun i => f i = 1) f).symm
  have h1 : ∑ i ∈ A.filter (fun i => f i = 1), f i = ((A.filter (fun i => f i = 1)).card : ℤ) := by
    have : ∑ i ∈ A.filter (fun i => f i = 1), f i = ∑ _i ∈ A.filter (fun i => f i = 1), (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
    simp [this]
  have h2 : ∑ i ∈ A.filter (fun i => ¬ f i = 1), f i =
      -((A.filter (fun i => ¬ f i = 1)).card : ℤ) := by
    have : ∑ i ∈ A.filter (fun i => ¬ f i = 1), f i =
        ∑ _i ∈ A.filter (fun i => ¬ f i = 1), (-1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨hiA, hne⟩
        rcases hf i hiA with h | h <;> [exact h; exact absurd h hne]
    simp [this]
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (p := fun i => f i = 1)
  rw [hsp, h1, h2]; omega

private lemma partialSum_succ {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) (k : Fin n) :
    partialSum s k.succ = partialSum s k.castSucc + (s k).1 := by
  rw [partialSum_def, partialSum_def]
  have hfilter : Finset.univ.filter (fun i : Fin n => i.1 < k.succ.1) =
      insert k (Finset.univ.filter (fun i : Fin n => i.1 < k.castSucc.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

private lemma exists_partialSum_eq_of_le {W : DirectedWalk} (hd : W.d = 1) {n : ℕ}
    (s : Fin n → W.jumpRange) {H : ℤ} (hH : 0 < H) :
    ∀ m (hm : m < n + 1), H ≤ partialSum s ⟨m, hm⟩ →
      ∃ m₀ : ℕ, ∃ hm₀ : m₀ < n + 1, partialSum s ⟨m₀, hm₀⟩ = H := by
  intro m
  induction m with
  | zero =>
    intro hm hle
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, partialSum_zero] at hle; omega
  | succ m ih =>
    intro hm hle
    have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
    by_cases hprev : H ≤ partialSum s ⟨m, hm'⟩
    · exact ih hm' hprev
    · let k : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hsucc : partialSum s ⟨m + 1, hm⟩ = partialSum s ⟨m, hm'⟩ + (s k).1 := partialSum_succ s k
      have hstep : (s k).1 ≤ 1 := by have := (W.mem_jumpRange_iff.mp (s k).2).2; omega
      exact ⟨m + 1, hm, by omega⟩

private def negJump (W : DirectedWalk) (hc : W.c = 1) (hd : W.d = 1)
    (x : W.jumpRange) : W.jumpRange :=
  ⟨-x.1, by rw [W.mem_jumpRange_iff]; have := W.mem_jumpRange_iff.mp x.2; omega⟩

private def reflectAfter (W : DirectedWalk) (hc : W.c = 1) (hd : W.d = 1) {n : ℕ}
    (m : ℕ) (s : Fin n → W.jumpRange) : Fin n → W.jumpRange :=
  fun i => if i.1 < m then s i else negJump W hc hd (s i)

private lemma reflectAfter_invol (W : DirectedWalk) (hc : W.c = 1) (hd : W.d = 1) {n : ℕ}
    (m : ℕ) (s : Fin n → W.jumpRange) :
    reflectAfter W hc hd m (reflectAfter W hc hd m s) = s := by
  ext i; simp only [reflectAfter]; split_ifs <;> simp [negJump]

private lemma walkWeight_reflectAfter {W : DirectedWalk} (hc : W.c = 1) (hd : W.d = 1)
    (hsym : ∀ j : ℤ, W.weight (-j) = W.weight j) {n : ℕ} (m : ℕ) (s : Fin n → W.jumpRange) :
    W.walkWeight (reflectAfter W hc hd m s) = W.walkWeight s := by
  rw [W.walkWeight_def, W.walkWeight_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [reflectAfter]; split_ifs
  · rfl
  · exact hsym (s i).1

private lemma partialSum_reflectAfter_of_le {W : DirectedWalk} (hc : W.c = 1) (hd : W.d = 1)
    {n : ℕ} (m : ℕ) (s : Fin n → W.jumpRange) (k : Fin (n + 1)) (hk : k.1 ≤ m) :
    partialSum (reflectAfter W hc hd m s) k = partialSum s k := by
  rw [partialSum_def, partialSum_def]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i.1 < m := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk
  simp [reflectAfter, him]

private lemma partialSum_reflectAfter_of_ge {W : DirectedWalk} (hc : W.c = 1) (hd : W.d = 1)
    {n : ℕ} {m : ℕ} (hm : m < n + 1) (s : Fin n → W.jumpRange)
    (k : Fin (n + 1)) (hk : m ≤ k.1) :
    partialSum (reflectAfter W hc hd m s) k = 2 * partialSum s ⟨m, hm⟩ - partialSum s k := by
  rw [partialSum_def, partialSum_def, partialSum_def]
  set F := Finset.univ.filter (fun i : Fin n => i.1 < k.1)
  have hsp1 := (Finset.sum_filter_add_sum_filter_not F (fun i : Fin n => i.1 < m)
    (fun i => (reflectAfter W hc hd m s i).1)).symm
  have hsp2 := (Finset.sum_filter_add_sum_filter_not F (fun i : Fin n => i.1 < m)
    (fun i => (s i).1)).symm
  have hlt : F.filter (fun i : Fin n => i.1 < m) =
      Finset.univ.filter (fun i : Fin n => i.1 < m) := by
    ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hp1 : ∑ i ∈ F.filter (fun i : Fin n => i.1 < m), (reflectAfter W hc hd m s i).1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), (s i).1 := by
    rw [hlt]
    exact Finset.sum_congr rfl fun i hi => by simp [reflectAfter, (Finset.mem_filter.mp hi).2]
  have hp2 : ∑ i ∈ F.filter (fun i : Fin n => ¬ i.1 < m), (reflectAfter W hc hd m s i).1 =
      -(∑ i ∈ F.filter (fun i : Fin n => ¬ i.1 < m), (s i).1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      simp [reflectAfter, negJump, (Finset.mem_filter.mp hi).2]
  rw [hlt] at hsp2; linarith

private lemma bridgeExceedingCount_eq_walkTargetCount_of_symmetric {W : DirectedWalk}
    (hc : W.c = 1) (hd : W.d = 1) (hsym : ∀ j : ℤ, W.weight (-j) = W.weight j) (h n : ℕ) :
    W.bridgeExceedingCount (h : ℝ) n = walkTargetCount W n (2 * ((h : ℤ) + 1)) := by
  classical
  set H : ℤ := (h : ℤ) + 1
  have hH : 0 < H := by omega
  rw [W.bridgeExceedingCount_def, walkTargetCount_def]
  have hrew : ∀ (P : (Fin n → W.jumpRange) → Prop),
      (∑ s : Fin n → W.jumpRange, @ite _ (P s) (Classical.propDecidable _) (W.walkWeight s) 0) =
      ∑ s ∈ Finset.univ.filter P, W.walkWeight s := fun P => by rw [Finset.sum_filter]
  rw [hrew, hrew]
  have hex_exc : ∀ s : Fin n → W.jumpRange, ExceedsHeight (h : ℝ) s →
      ∃ m : ℕ, ∃ hm : m < n + 1, partialSum s ⟨m, hm⟩ = H := fun s hs => by
    rcases exceedsHeight_iff.mp hs with ⟨k, hk⟩
    have hlt : (h : ℤ) < partialSum s k := by exact_mod_cast hk
    have hk_eq : partialSum s ⟨k.1, k.2⟩ = partialSum s k := rfl
    exact exists_partialSum_eq_of_le hd s hH k.1 k.2 (by omega)
  have hex_tgt : ∀ s : Fin n → W.jumpRange, partialSum s (Fin.last n) = 2 * H →
      ∃ m : ℕ, ∃ hm : m < n + 1, partialSum s ⟨m, hm⟩ = H := fun s hs => by
    have hl : partialSum s ⟨n, Nat.lt_succ_self n⟩ = partialSum s (Fin.last n) := rfl
    exact exists_partialSum_eq_of_le hd s hH n (Nat.lt_succ_self n) (by omega)
  let hitTime : (Fin n → W.jumpRange) → ℕ := fun s =>
    if hex : ∃ m : ℕ, ∃ hm : m < n + 1, partialSum s ⟨m, hm⟩ = H then Nat.find hex else 0
  have hitTime_spec : ∀ s (hex : ∃ m : ℕ, ∃ hm : m < n + 1, partialSum s ⟨m, hm⟩ = H),
      ∃ hm : hitTime s < n + 1, partialSum s ⟨hitTime s, hm⟩ = H := fun s hex => by
    simp only [hitTime, hex, ↓reduceDIte]; exact Nat.find_spec hex
  have hitTime_refl : ∀ s (hex : ∃ m : ℕ, ∃ hm : m < n + 1, partialSum s ⟨m, hm⟩ = H),
      hitTime (reflectAfter W hc hd (hitTime s) s) = hitTime s := fun s hex => by
    set m := hitTime s
    rcases hitTime_spec s hex with ⟨hm, hval⟩
    have hex' : ∃ m' : ℕ, ∃ hm' : m' < n + 1,
        partialSum (reflectAfter W hc hd m s) ⟨m', hm'⟩ = H :=
      ⟨m, hm, by rw [partialSum_reflectAfter_of_le hc hd m s ⟨m, hm⟩ le_rfl]; exact hval⟩
    have hm_eq : m = Nat.find hex := by simp only [m, hitTime, hex, ↓reduceDIte]
    simp only [hitTime, hex', ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex' ⟨hm, ?_⟩) ?_
    · rw [partialSum_reflectAfter_of_le hc hd m s ⟨m, hm⟩ le_rfl]; exact hval
    · by_contra hlt; push Not at hlt
      rcases Nat.find_spec hex' with ⟨hm', hval'⟩
      rw [partialSum_reflectAfter_of_le hc hd m s ⟨Nat.find hex', hm'⟩ (le_of_lt hlt)] at hval'
      exact Nat.find_min hex (by omega) ⟨hm', hval'⟩
  refine Finset.sum_bij (fun s _ => reflectAfter W hc hd (hitTime s) s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBridge_iff] at hs ⊢
    rcases hitTime_spec s (hex_exc s hs.2) with ⟨hm, hval⟩
    rw [partialSum_reflectAfter_of_ge hc hd hm s (Fin.last n) (Nat.le_of_lt_succ hm), hval, hs.1]
    ring
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    have hm_eq : hitTime s₁ = hitTime s₂ := by
      rw [← hitTime_refl s₁ (hex_exc s₁ hs₁.2), heq, hitTime_refl s₂ (hex_exc s₂ hs₂.2)]
    have := congrArg (reflectAfter W hc hd (hitTime s₁)) heq
    rw [reflectAfter_invol, hm_eq, reflectAfter_invol] at this; exact this
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases hitTime_spec t (hex_tgt t ht) with ⟨hm, hval⟩
    let s := reflectAfter W hc hd (hitTime t) t
    have hts : hitTime s = hitTime t := hitTime_refl t (hex_tgt t ht)
    refine ⟨s, ?_, by simp only [s, hts, reflectAfter_invol]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBridge_iff, exceedsHeight_iff]
    refine ⟨?_, ⟨⟨hitTime t, hm⟩, ?_⟩⟩
    · rw [partialSum_reflectAfter_of_ge hc hd hm t (Fin.last n) (Nat.le_of_lt_succ hm), hval, ht]
      ring
    · rw [partialSum_reflectAfter_of_le hc hd (hitTime t) t ⟨hitTime t, hm⟩ le_rfl, hval]; simp [H]
  · intro s _; exact (walkWeight_reflectAfter hc hd hsym (hitTime s) s).symm

/-- Reflection principle for `motzkinWalk`: bridges of length `n` exceeding `h` are equinumerous
with Motzkin paths of length `n` ending at `2(h + 1)`. -/
theorem motzkin_bridgeExceedingCount_eq_target (h n : ℕ) :
    motzkinWalk.bridgeExceedingCount (h : ℝ) n =
      walkTargetCount motzkinWalk n (2 * (h + 1 : ℤ)) := by
  refine bridgeExceedingCount_eq_walkTargetCount_of_symmetric motzkinWalk_c motzkinWalk_d ?_ h n
  intro j; rw [motzkinWalk_weight, motzkinWalk_weight]; exact if_congr (by omega) rfl rfl

private lemma dyck_walkTargetCount_even (m k : ℕ) :
    walkTargetCount dyckWalk (2 * m) (2 * k : ℤ) = (Nat.choose (2 * m) (m + k) : ℚ) := by
  classical
  rw [walkTargetCount_def]
  have h1 : (1 : ℤ) ∈ dyckWalk.jumpRange := by rw [dyckWalk_jumpRange]; decide
  have hm1 : (-1 : ℤ) ∈ dyckWalk.jumpRange := by rw [dyckWalk_jumpRange]; decide
  have hwt : ∀ s : Fin (2 * m) → dyckWalk.jumpRange,
      dyckWalk.walkWeight s = if (∀ i, (s i).1 = -1 ∨ (s i).1 = 1) then 1 else 0 := fun s => by
    rw [dyckWalk.walkWeight_def]
    split_ifs with hall
    · exact Finset.prod_eq_one fun i _ => by rw [dyckWalk_weight]; simp [hall i]
    · push Not at hall; rcases hall with ⟨i, hi1, hi2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [dyckWalk_weight]; simp [hi1, hi2])
  have hsum :
      (∑ s : Fin (2 * m) → dyckWalk.jumpRange,
        @ite _ (partialSum s (Fin.last (2 * m)) = (2 * k : ℤ)) (Classical.propDecidable _)
          (dyckWalk.walkWeight s) 0) =
      ((Finset.univ.filter (fun s : Fin (2 * m) → dyckWalk.jumpRange =>
          partialSum s (Fin.last (2 * m)) = (2 * k : ℤ) ∧
          ∀ i, (s i).1 = -1 ∨ (s i).1 = 1)).card : ℚ) := by
    have hcongr :
        (∑ s : Fin (2 * m) → dyckWalk.jumpRange,
          @ite _ (partialSum s (Fin.last (2 * m)) = (2 * k : ℤ)) (Classical.propDecidable _)
            (dyckWalk.walkWeight s) 0) =
        ∑ s : Fin (2 * m) → dyckWalk.jumpRange,
          if partialSum s (Fin.last (2 * m)) = (2 * k : ℤ) ∧
            ∀ i, (s i).1 = -1 ∨ (s i).1 = 1 then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hwt s]; by_cases h1' : partialSum s (Fin.last (2 * m)) = (2 * k : ℤ) <;>
        by_cases h2' : ∀ i, (s i).1 = -1 ∨ (s i).1 = 1 <;> simp [h1', h2']
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]; congr 1
  have hcard :
      (Finset.univ.filter (fun s : Fin (2 * m) → dyckWalk.jumpRange =>
          partialSum s (Fin.last (2 * m)) = (2 * k : ℤ) ∧
          ∀ i, (s i).1 = -1 ∨ (s i).1 = 1)).card =
      (Finset.powersetCard (m + k) (Finset.univ : Finset (Fin (2 * m)))).card := by
    refine Finset.card_bij
      (fun s _ => Finset.univ.filter (fun i : Fin (2 * m) => (s i).1 = 1)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partialSum_last] at hs
      have hpm := sum_pm_one (Finset.univ : Finset (Fin (2 * m))) (fun i => (s i).1)
        (fun i _ => hs.2 i)
      simp only [Finset.card_univ, Fintype.card_fin] at hpm
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      ext i
      have hiff : (s₁ i).1 = 1 ↔ (s₂ i).1 = 1 := by simpa using Finset.ext_iff.mp heq i
      rcases hs₁.2 i with h1' | h1' <;> rcases hs₂.2 i with h2' | h2' <;> omega
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      let s : Fin (2 * m) → dyckWalk.jumpRange := fun i => if i ∈ P then ⟨1, h1⟩ else ⟨-1, hm1⟩
      have hPeq : Finset.univ.filter (fun i : Fin (2 * m) => (s i).1 = 1) = P := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]; split_ifs <;> simp_all
      refine ⟨s, ?_, hPeq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partialSum_last]
      have hpm := sum_pm_one (Finset.univ : Finset (Fin (2 * m))) (fun i => (s i).1)
        (fun i _ => by simp only [s]; split_ifs <;> simp)
      simp only [hPeq, hP.2, Finset.card_univ, Fintype.card_fin] at hpm
      exact ⟨by omega, fun i => by simp only [s]; split_ifs <;> simp⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact count of unbounded Dyck bridges of even length `2m`: `C(2m, m)`. -/
theorem dyck_unboundedBridgeCount (m : ℕ) :
    dyckWalk.unboundedBridgeCount (2 * m) = (Nat.choose (2 * m) m : ℚ) := by
  rw [← walkTargetCount_zero_eq_unboundedBridgeCount]
  simpa using dyck_walkTargetCount_even m 0

/-- Exact count of Dyck bridges of even length `2m` exceeding height `h`: `C(2m, m + h + 1)`. -/
theorem dyck_bridgeExceedingCount (h m : ℕ) :
    dyckWalk.bridgeExceedingCount (h : ℝ) (2 * m) =
      (Nat.choose (2 * m) (m + h + 1) : ℚ) := by
  have hrefl : dyckWalk.bridgeExceedingCount (h : ℝ) (2 * m) =
      walkTargetCount dyckWalk (2 * m) (2 * ((h : ℤ) + 1)) := by
    refine bridgeExceedingCount_eq_walkTargetCount_of_symmetric dyckWalk_c dyckWalk_d ?_ h (2 * m)
    intro j; rw [dyckWalk_weight, dyckWalk_weight]; exact if_congr (by omega) rfl rfl
  rw [hrefl, show (2 * ((h : ℤ) + 1)) = (2 * (h + 1 : ℕ) : ℤ) by push_cast; ring,
    dyck_walkTargetCount_even m (h + 1)]
  simp [add_assoc]

/-- Exact exceedance probability for Dyck bridges of even length `2m`. -/
theorem dyck_bridgeExceedanceProb (h m : ℕ) :
    dyckWalk.bridgeExceedanceProb (h : ℝ) (2 * m) =
      (Nat.choose (2 * m) (m + h + 1) : ℝ) / (Nat.choose (2 * m) m : ℝ) := by
  rw [dyckWalk.bridgeExceedanceProb_def, dyck_bridgeExceedingCount, dyck_unboundedBridgeCount]
  push_cast; rfl

/-- Exact binomial-sum formula for Motzkin paths of length `n` ending at even altitude `2k`. -/
theorem motzkin_walkTargetCount_even (n k : ℕ) :
    walkTargetCount motzkinWalk n (2 * k : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) * Nat.choose (2 * j) (j + k) : ℚ) := by
  classical
  rw [walkTargetCount_def]
  have h1 : (1 : ℤ) ∈ motzkinWalk.jumpRange := by rw [motzkinWalk_jumpRange]; decide
  have h0 : (0 : ℤ) ∈ motzkinWalk.jumpRange := by rw [motzkinWalk_jumpRange]; decide
  have hm1 : (-1 : ℤ) ∈ motzkinWalk.jumpRange := by rw [motzkinWalk_jumpRange]; decide
  have hs_cases : ∀ (s : Fin n → motzkinWalk.jumpRange) (i : Fin n),
      (s i).1 = -1 ∨ (s i).1 = 0 ∨ (s i).1 = 1 := fun s i => by
    have hmem := motzkinWalk.mem_jumpRange_iff.mp (s i).2
    rw [motzkinWalk_c, motzkinWalk_d] at hmem; omega
  have hsum_nz : ∀ s : Fin n → motzkinWalk.jumpRange,
      (∑ i : Fin n, (s i).1) =
        2 * ((Finset.univ.filter (fun i : Fin n => (s i).1 = 1)).card : ℤ) -
          ((Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0)).card : ℤ) := fun s => by
    set A := Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0)
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i => (s i).1 ≠ 0) (fun i => (s i).1)).symm
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (s i).1 ≠ 0), (s i).1 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; push Not at h; exact h
    have hfilt : A.filter (fun i => (s i).1 = 1) =
        Finset.univ.filter (fun i : Fin n => (s i).1 = 1) := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hpm := sum_pm_one A (fun i => (s i).1) fun i hi => by
      have hne := (Finset.mem_filter.mp hi).2; rcases hs_cases s i with h | h | h <;> omega
    rw [hsp, hzero, add_zero, hpm, hfilt]
  have hwt : ∀ s : Fin n → motzkinWalk.jumpRange, motzkinWalk.walkWeight s = 1 := fun s => by
    rw [motzkinWalk.walkWeight_def]
    exact Finset.prod_eq_one fun i _ => by rw [motzkinWalk_weight]; simp [hs_cases s i]
  have hsum :
      (∑ s : Fin n → motzkinWalk.jumpRange,
        @ite _ (partialSum s (Fin.last n) = (2 * k : ℤ)) (Classical.propDecidable _)
          (motzkinWalk.walkWeight s) 0) =
      ((Finset.univ.filter (fun s : Fin n → motzkinWalk.jumpRange =>
          partialSum s (Fin.last n) = (2 * k : ℤ))).card : ℚ) := by
    have hcongr :
        (∑ s : Fin n → motzkinWalk.jumpRange,
          @ite _ (partialSum s (Fin.last n) = (2 * k : ℤ)) (Classical.propDecidable _)
            (motzkinWalk.walkWeight s) 0) =
        ∑ s : Fin n → motzkinWalk.jumpRange,
          if partialSum s (Fin.last n) = (2 * k : ℤ) then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun s _ => by rw [hwt s]; split_ifs <;> rfl
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]; norm_cast
  let T : Finset (Σ j : ℕ, Σ A : Finset (Fin n), Finset (Fin n)) :=
    (Finset.range (n / 2 + 1)).sigma fun j =>
      (Finset.powersetCard (2 * j) (Finset.univ : Finset (Fin n))).sigma fun A =>
        Finset.powersetCard (j + k) A
  have hT_card : T.card =
      ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * Nat.choose (2 * j) (j + k) := by
    simp only [T, Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ A ∈ Finset.powersetCard (2 * j) (Finset.univ : Finset (Fin n)),
        (Finset.powersetCard (j + k) A).card =
        ∑ _A ∈ Finset.powersetCard (2 * j) (Finset.univ : Finset (Fin n)),
          Nat.choose (2 * j) (j + k) :=
      Finset.sum_congr rfl fun A hA => by
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hA).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← hT_card]
  refine Finset.card_bij
    (fun s _ =>
      ⟨(Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0)).card / 2,
       ⟨Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0),
        Finset.univ.filter (fun i : Fin n => (s i).1 = 1)⟩⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partialSum_last] at hs
    have hPA : Finset.univ.filter (fun i : Fin n => (s i).1 = 1) ⊆
        Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hAle : (Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0)).card ≤ n := by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0))
    have hnz := hsum_nz s
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨by omega, ⟨Finset.subset_univ _, by omega⟩, ⟨hPA, by omega⟩⟩
  · intro s₁ _ s₂ _ heq
    have hA : Finset.univ.filter (fun i : Fin n => (s₁ i).1 ≠ 0) =
        Finset.univ.filter (fun i : Fin n => (s₂ i).1 ≠ 0) := by
      simpa using congrArg (fun x => x.2.1) heq
    have hP : Finset.univ.filter (fun i : Fin n => (s₁ i).1 = 1) =
        Finset.univ.filter (fun i : Fin n => (s₂ i).1 = 1) := by
      simpa using congrArg (fun x => x.2.2) heq
    ext i
    have hne : (s₁ i).1 ≠ 0 ↔ (s₂ i).1 ≠ 0 := by simpa using Finset.ext_iff.mp hA i
    have heq1 : (s₁ i).1 = 1 ↔ (s₂ i).1 = 1 := by simpa using Finset.ext_iff.mp hP i
    rcases hs_cases s₁ i with h1' | h1' | h1' <;> rcases hs_cases s₂ i with h2' | h2' | h2' <;>
      simp_all
  · rintro ⟨j, A, P⟩ hT
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hT
    rcases hT with ⟨_, ⟨_, hAcard⟩, ⟨hPA, hPcard⟩⟩
    let s : Fin n → motzkinWalk.jumpRange := fun i =>
      if i ∈ P then ⟨1, h1⟩ else if i ∈ A then ⟨-1, hm1⟩ else ⟨0, h0⟩
    have hAeq : Finset.univ.filter (fun i : Fin n => (s i).1 ≠ 0) = A := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hiP : i ∈ P
      · simp [hiP, hPA hiP]
      · by_cases hiA : i ∈ A <;> simp [hiP, hiA]
    have hPeq : Finset.univ.filter (fun i : Fin n => (s i).1 = 1) = P := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hiP : i ∈ P
      · simp [hiP]
      · by_cases hiA : i ∈ A <;> simp [hiP, hiA]
    refine ⟨s, ?_, by simp only [hAeq, hPeq, hAcard]; simp [show 2 * j / 2 = j by omega]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partialSum_last]
    have hnz := hsum_nz s
    rw [hAeq, hPeq, hAcard, hPcard] at hnz; omega

/-! ### Section 2: Binomial-Ratio Monotonicity and Exponential Bound -/

private lemma choose_two_succ (j k : ℕ) (hk : k ≤ j) :
    (2 * j + 2) * (2 * j + 1) * Nat.choose (2 * j) (j + k) =
      Nat.choose (2 * (j + 1)) (j + 1 + k) * ((j + 1 + k) * (j + 1 - k)) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * j) (j + k)
  have h2 := Nat.choose_succ_right_eq (2 * j + 1) (j + k)
  have h3 := Nat.add_one_mul_choose_eq (2 * j + 1) (j + k)
  rw [show 2 * j + 1 - (j + k) = j + 1 - k by omega] at h2
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, show j + 1 + k = j + k + 1 by omega]
  calc
    (2 * j + 2) * (2 * j + 1) * Nat.choose (2 * j) (j + k)
        = (2 * j + 1 + 1) * ((2 * j + 1) * Nat.choose (2 * j) (j + k)) := by ring
    _ = (2 * j + 1 + 1) * (Nat.choose (2 * j + 1) (j + k) * (j + 1 - k)) := by rw [h1, h2]
    _ = ((2 * j + 1 + 1) * Nat.choose (2 * j + 1) (j + k)) * (j + 1 - k) := by ring
    _ = Nat.choose (2 * j + 1 + 1) (j + k + 1) * ((j + k + 1) * (j + 1 - k)) := by rw [h3]; ring

private lemma central_binomial_ratio_step (k j : ℕ) :
    (Nat.choose (2 * j) (j + k) : ℝ) / (Nat.choose (2 * j) j : ℝ) ≤
      (Nat.choose (2 * (j + 1)) (j + 1 + k) : ℝ) / (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) := by
  have hc1 : (0 : ℝ) < (Nat.choose (2 * j) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j)
  have hc2 : (0 : ℝ) < (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ 2 * (j + 1))
  rw [div_le_div_iff₀ hc1 hc2]; norm_cast
  by_cases hkj : k ≤ j
  · have hk := choose_two_succ j k hkj
    have h0 := choose_two_succ j 0 (Nat.zero_le j)
    simp only [add_zero, Nat.sub_zero] at h0
    have hmul :
        (Nat.choose (2 * j) (j + k) * Nat.choose (2 * (j + 1)) (j + 1) * ((j + 1) * (j + 1))) *
          ((2 * j + 2) * (2 * j + 1)) =
        (Nat.choose (2 * (j + 1)) (j + 1 + k) * Nat.choose (2 * j) j *
          ((j + 1 + k) * (j + 1 - k))) * ((2 * j + 2) * (2 * j + 1)) := by
      calc
        _ = ((2 * j + 2) * (2 * j + 1) * Nat.choose (2 * j) (j + k)) *
            (Nat.choose (2 * (j + 1)) (j + 1) * ((j + 1) * (j + 1))) := by ring
        _ = (Nat.choose (2 * (j + 1)) (j + 1 + k) * ((j + 1 + k) * (j + 1 - k))) *
            ((2 * j + 2) * (2 * j + 1) * Nat.choose (2 * j) j) := by rw [hk, ← h0]
        _ = _ := by ring
    have heq := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hsq : (j + 1 + k) * (j + 1 - k) ≤ (j + 1) * (j + 1) := by
      have hkj' : k ≤ j + 1 := by omega
      zify [hkj']; nlinarith
    have hle :
        Nat.choose (2 * j) (j + k) * Nat.choose (2 * (j + 1)) (j + 1) * ((j + 1) * (j + 1)) ≤
        Nat.choose (2 * (j + 1)) (j + 1 + k) * Nat.choose (2 * j) j * ((j + 1) * (j + 1)) := by
      rw [heq]; exact Nat.mul_le_mul_left _ hsq
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _

/-- Monotonicity in `j` of the normalized central binomial tail ratio `C(2j, j + k) / C(2j, j)`. -/
theorem central_binomial_ratio_mono (k : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (Nat.choose (2 * j₁) (j₁ + k) : ℝ) / (Nat.choose (2 * j₁) j₁ : ℝ) ≤
      (Nat.choose (2 * j₂) (j₂ + k) : ℝ) / (Nat.choose (2 * j₂) j₂ : ℝ) := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih => exact le_trans ih (central_binomial_ratio_step k j)

/-- A Motzkin bridge of length `n` has exceedance probability at most the corresponding Dyck
bridge exceedance probability of length `2 ⌊n / 2⌋`. -/
theorem motzkin_bridgeExceedanceProb_le_dyck (h n : ℕ) :
    motzkinWalk.bridgeExceedanceProb (h : ℝ) n ≤
      (Nat.choose (2 * (n / 2)) (n / 2 + h + 1) : ℝ) /
        (Nat.choose (2 * (n / 2)) (n / 2) : ℝ) := by
  rw [motzkinWalk.bridgeExceedanceProb_def, motzkin_bridgeExceedingCount_eq_target,
    ← walkTargetCount_zero_eq_unboundedBridgeCount,
    show (2 * (h + 1 : ℤ)) = (2 * (h + 1 : ℕ) : ℤ) by push_cast; ring,
    motzkin_walkTargetCount_even n (h + 1),
    show (0 : ℤ) = (2 * (0 : ℕ) : ℤ) by simp, motzkin_walkTargetCount_even n 0]
  push_cast
  set R : ℝ :=
    (Nat.choose (2 * (n / 2)) (n / 2 + h + 1) : ℝ) / (Nat.choose (2 * (n / 2)) (n / 2) : ℝ)
  have hden_pos : (0 : ℝ) < ∑ j ∈ Finset.range (n / 2 + 1),
      (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ) := by
    have hle := Finset.single_le_sum
      (f := fun j => (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos (n / 2)))
    have h0val : (0 : ℝ) < (Nat.choose n (2 * 0) : ℝ) * (Nat.choose (2 * 0) (0 + 0) : ℝ) := by simp
    exact lt_of_lt_of_le h0val hle
  rw [div_le_iff₀ hden_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hmono : (Nat.choose (2 * j) (j + (h + 1)) : ℝ) / (Nat.choose (2 * j) j : ℝ) ≤ R := by
    simpa [R, add_assoc] using
      central_binomial_ratio_mono (h + 1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hcpos : (0 : ℝ) < (Nat.choose (2 * j) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j)
  calc
    (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + (h + 1)) : ℝ)
        ≤ (Nat.choose n (2 * j) : ℝ) * (R * (Nat.choose (2 * j) j : ℝ)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hcpos).mp hmono) (by positivity)
    _ = R * ((Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ)) := by simp; ring

private lemma central_binomial_ratio_eq_prod (m : ℕ) :
    ∀ k ≤ m,
      (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) =
        ∏ j ∈ Finset.range k, ((m - j : ℝ) / (m + j + 1 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hc : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2 * m))
    simp [div_self hc]
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    have hstep_nat := Nat.choose_succ_right_eq (2 * m) (m + k)
    rw [show 2 * m - (m + k) = m - k by omega] at hstep_nat
    have hstep_real :
        (Nat.choose (2 * m) (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) =
          (Nat.choose (2 * m) (m + k) : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      rw [show m + (k + 1) = m + k + 1 by omega, ← Nat.cast_sub (show k ≤ m by omega)]
      exact_mod_cast hstep_nat
    have hden1 : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2 * m))
    have hden2 : ((m : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden1, hden2]; linarith [hstep_real]

private lemma sum_range_two_mul_add_one (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Gaussian-type upper bound on the central binomial tail ratio:
`C(2m, m + k) / C(2m, m) ≤ exp(-k^2 / (m + k))` for `k ≤ m`. -/
theorem central_binomial_ratio_le_exp (m k : ℕ) (hk : k ≤ m) :
    (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) ≤
      Real.exp (-(k : ℝ) ^ 2 / ((m : ℝ) + (k : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2 * m))
    simp [div_self hc]
  rw [central_binomial_ratio_eq_prod m k hk]
  have hprod_le :
      (∏ j ∈ Finset.range k, ((m - j : ℝ) / (m + j + 1 : ℝ))) ≤
        ∏ j ∈ Finset.range k, Real.exp (-((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ)))) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j hj
      have hjle : (j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hj)) hk
      exact div_nonneg (by linarith) (by positivity)
    · intro j hj
      have hden_pos : (0 : ℝ) < (m : ℝ) + (j : ℝ) + 1 := by positivity
      have hden_le : (m : ℝ) + (j : ℝ) + 1 ≤ (m : ℝ) + (k : ℝ) := by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        linarith
      have hrew : ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + (j : ℝ) + 1) =
          1 - (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) := by
        field_simp [ne_of_gt hden_pos]; ring
      have hfrac := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 * (j : ℝ) + 1 by positivity)
        hden_pos hden_le
      calc
        ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + (j : ℝ) + 1)
            = 1 - (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) := hrew
        _ ≤ -((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ))) + 1 := by linarith
        _ ≤ Real.exp (-((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ)))) := Real.add_one_le_exp _
  calc
    _ ≤ ∏ j ∈ Finset.range k, Real.exp (-((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ)))) := hprod_le
    _ = Real.exp (∑ j ∈ Finset.range k, -((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ)))) := by
          rw [Real.exp_sum]
    _ = Real.exp (-(k : ℝ) ^ 2 / ((m : ℝ) + (k : ℝ))) := by
          congr 1; rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_two_mul_add_one]; ring

/-! ### Sections 3 & 4: Refutations of Theorems 3 and 6 -/

private lemma dyck_tail_le_exp_neg_three {n : ℕ} (hn : 100 ≤ n) :
    (Nat.choose (2 * (n / 2))
        (n / 2 + Nat.floor (1 * Real.sqrt 2 * Real.sqrt (n : ℝ)) + 1) : ℝ) /
      (Nat.choose (2 * (n / 2)) (n / 2) : ℝ) ≤ Real.exp (-3) := by
  have hnonneg : 0 ≤ 1 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
  set h : ℕ := Nat.floor (1 * Real.sqrt 2 * Real.sqrt (n : ℝ))
  set m : ℕ := n / 2
  set k : ℕ := h + 1
  by_cases hkm : k ≤ m
  · refine le_trans (by simpa [m, k, add_assoc] using central_binomial_ratio_le_exp m k hkm) ?_
    apply Real.exp_le_exp.mpr
    have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_lt : Real.sqrt 2 * Real.sqrt (n : ℝ) < (k : ℝ) := by
      simpa [h, k] using Nat.lt_floor_add_one (1 * Real.sqrt 2 * Real.sqrt (n : ℝ))
    have hk_sq : 2 * (n : ℝ) < (k : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (n : ℝ)]) hsqrt_lt
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq; exact hsq
    have hk_le : (k : ℝ) ≤ (n : ℝ) / 6 := by
      have hfl : (h : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        simpa [h] using Nat.floor_le hnonneg
      have h2 : (Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 6 - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; nlinarith
      have hsqrt_le : Real.sqrt 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 6 - 1 := by
        nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt (n : ℝ) - ((n : ℝ) / 6 - 1)),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg (n : ℝ)]
      have : (k : ℝ) = (h : ℝ) + 1 := by simp [k]
      linarith
    have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    have hden_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by positivity
    have hgoal : -(k : ℝ) ^ 2 / ((m : ℝ) + (k : ℝ)) ≤ -3 := by rw [div_le_iff₀ hden_pos]; linarith
    simpa [m, k] using hgoal
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [le_of_lt (Real.exp_pos (-3))]

/-- Explicit eventual upper bound for Motzkin bridges at `x = 1`: for all `n ≥ 100`,
`β_n^{> √2 √n} ≤ exp(-3)`. -/
theorem motzkin_bridgeExceedanceProb_le_exp_neg_three {n : ℕ} (hn : 100 ≤ n) :
    motzkinWalk.bridgeExceedanceProb (1 * Real.sqrt 2 * Real.sqrt (n : ℝ)) n ≤
      Real.exp (-3) := by
  rw [motzkinWalk.bridgeExceedanceProb_def,
    motzkin_bridgeExceedingCount_floor _ (by positivity) n,
    ← motzkinWalk.bridgeExceedanceProb_def]
  exact le_trans (motzkin_bridgeExceedanceProb_le_dyck _ n) (dyck_tail_le_exp_neg_three hn)

/-- Refutation of Theorem 3 (`theo:rayleighnoper`, `rhbridge.tex:1517–1530`): for the aperiodic
reduced Motzkin walk (`motzkinWalk_standing_hypotheses`, with `τ = 1`, `ρ = 1/3`, `σ = √2`),
at `x = 1 > 0`, `β_n^{> x σ √n}` does not converge to `exp(-2 x² ρ / τ²) = exp(-2/3)`. -/
theorem theorem_rayleighnoper_false :
    ¬ Filter.Tendsto
      (fun n : ℕ =>
        motzkinWalk.bridgeExceedanceProb (1 * Real.sqrt 2 * Real.sqrt (n : ℝ)) n)
      Filter.atTop
      (nhds (Real.exp (-2 * (1 : ℝ) ^ 2 * (1 / 3 : ℝ) / (1 : ℝ) ^ 2))) := by
  intro htend
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      motzkinWalk.bridgeExceedanceProb (1 * Real.sqrt 2 * Real.sqrt (n : ℝ)) n ≤ Real.exp (-3) :=
    Filter.eventually_atTop.mpr ⟨100, fun _ hn => motzkin_bridgeExceedanceProb_le_exp_neg_three hn⟩
  have hle := le_of_tendsto htend hev
  have hlt : Real.exp (-3) < Real.exp (-2 * (1 : ℝ) ^ 2 * (1 / 3 : ℝ) / (1 : ℝ) ^ 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Explicit eventual upper bound for Dyck bridges at `x = 1`: for all `m ≥ 100`,
`β_{2m}^{> √2 √(2m)} ≤ exp(-3)`. -/
theorem dyck_bridgeExceedanceProb_le_exp_neg_three {m : ℕ} (hm : 100 ≤ m) :
    dyckWalk.bridgeExceedanceProb (1 * Real.sqrt 2 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m) ≤
      Real.exp (-3) := by
  rw [dyckWalk.bridgeExceedanceProb_def,
    dyck_bridgeExceedingCount_floor _ (by positivity) (2 * m),
    ← dyckWalk.bridgeExceedanceProb_def, dyck_bridgeExceedanceProb]
  simpa [show (2 * m) / 2 = m by omega] using dyck_tail_le_exp_neg_three (n := 2 * m) (by omega)

/-- Refutation of Theorem 6 (`theo:rayleighperiodic`, `rhbridge.tex:2297–2309`): for the
period-2 reduced Dyck walk (`dyckWalk_standing_hypotheses`, with `τ = 1`, `ρ = 1/2`, `σ = √2`),
at `x = 1 > 0` along `n = 2m`, `β_{2m}^{> x σ √(2m)}` does not converge to
`exp(-2 x² ρ / τ²) = exp(-1)`. -/
theorem theorem_rayleighperiodic_false :
    ¬ Filter.Tendsto
      (fun m : ℕ =>
        dyckWalk.bridgeExceedanceProb
          (1 * Real.sqrt 2 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m))
      Filter.atTop
      (nhds (Real.exp (-2 * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) / (1 : ℝ) ^ 2))) := by
  intro htend
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      dyckWalk.bridgeExceedanceProb
        (1 * Real.sqrt 2 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m) ≤ Real.exp (-3) :=
    Filter.eventually_atTop.mpr ⟨100, fun _ hm => dyck_bridgeExceedanceProb_le_exp_neg_three hm⟩
  have hle := le_of_tendsto htend hev
  have hlt : Real.exp (-3) < Real.exp (-2 * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) / (1 : ℝ) ^ 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### Section 5: Refutation of Theorem 4 (`theo:stringrayleigh`) -/

private lemma central_binomial_le_div_sqrt (j : ℕ) :
    (Nat.choose (2 * j) j : ℝ) ≤ (4 : ℝ) ^ j / Real.sqrt (2 * (j : ℝ) + 1) := by
  have hsq_n : (Nat.choose (2 * j) j) ^ 2 * (2 * j + 1) ≤ 16 ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h0 := choose_two_succ j 0 (Nat.zero_le j)
      simp only [add_zero, Nat.sub_zero] at h0
      have hstep : (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) =
          2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j); linarith
      have hquad : 4 * (2 * j + 1) * (2 * (j + 1) + 1) ≤ 16 * (j + 1) ^ 2 := by nlinarith
      have hscaled :
          (j + 1) ^ 2 * ((Nat.choose (2 * (j + 1)) (j + 1)) ^ 2 * (2 * (j + 1) + 1)) ≤
            (j + 1) ^ 2 * 16 ^ (j + 1) := by
        calc
          _ = ((j + 1) * Nat.choose (2 * (j + 1)) (j + 1)) ^ 2 * (2 * (j + 1) + 1) := by ring
          _ = (4 * (2 * j + 1) * (2 * (j + 1) + 1)) *
                ((Nat.choose (2 * j) j) ^ 2 * (2 * j + 1)) := by rw [hstep]; ring
          _ ≤ (16 * (j + 1) ^ 2) * 16 ^ j := Nat.mul_le_mul hquad ih
          _ = (j + 1) ^ 2 * 16 ^ (j + 1) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hscaled (by positivity)
  have hsq_nat : ((Nat.choose (2 * j) j : ℝ) ^ 2) * (2 * (j : ℝ) + 1) ≤ (16 : ℝ) ^ j := by
    exact_mod_cast hsq_n
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * (j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq :
      ((Nat.choose (2 * j) j : ℝ) * Real.sqrt (2 * (j : ℝ) + 1)) ^ 2 ≤ ((4 : ℝ) ^ j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2, pow_mul]
    norm_num; exact hsq_nat
  nlinarith [sq_nonneg ((Nat.choose (2 * j) j : ℝ) * Real.sqrt (2 * (j : ℝ) + 1) - (4 : ℝ) ^ j),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j,
    Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * j) j), hsqrt_pos]

private lemma probMotzkin_unboundedBridgeCount_eq (n : ℕ) :
    probMotzkinWalk.unboundedBridgeCount n = motzkinWalk.unboundedBridgeCount n / 3 ^ n := by
  classical
  rw [probMotzkinWalk.unboundedBridgeCount_def, motzkinWalk.unboundedBridgeCount_def,
    Finset.sum_div]
  have hrange : probMotzkinWalk.jumpRange = motzkinWalk.jumpRange := by
    rw [probMotzkinWalk_jumpRange, motzkinWalk_jumpRange]
  let e : (Fin n → probMotzkinWalk.jumpRange) ≃ (Fin n → motzkinWalk.jumpRange) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun x => ⟨x.1, hrange ▸ x.2⟩
        invFun := fun x => ⟨x.1, hrange.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hbridge : IsBridge s ↔ IsBridge (e s) := by simp only [isBridge_iff, partialSum_last]; rfl
  have hwt : probMotzkinWalk.walkWeight s = motzkinWalk.walkWeight (e s) / 3 ^ n := by
    rw [probMotzkinWalk.walkWeight_def, motzkinWalk.walkWeight_def]
    have hprod : (∏ i : Fin n, probMotzkinWalk.weight (s i).1) =
        ∏ i : Fin n, (motzkinWalk.weight (e s i).1 / 3) :=
      Finset.prod_congr rfl fun i _ => by
        change probMotzkinWalk.weight (s i).1 = motzkinWalk.weight (s i).1 / 3
        rw [probMotzkinWalk_weight, motzkinWalk_weight]; split_ifs <;> norm_num
    rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hb : IsBridge s
  · simp [hb, hbridge.mp hb, hwt]
  · have hb' : ¬ IsBridge (e s) := fun h => hb (hbridge.mpr h)
    simp [hb, hb']

private lemma sum_even_subset_le {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (n / 2 + 1))
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ j ∈ S, f (2 * j)) ≤ ∑ x ∈ Finset.range (n + 1), f x := by
  have hsub : S.image (fun j => 2 * j) ⊆ Finset.range (n + 1) := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hS hj); omega)
  calc
    (∑ j ∈ S, f (2 * j)) = ∑ x ∈ S.image (fun j => 2 * j), f x := by
      rw [Finset.sum_image]; intro a _ b _ hab; dsimp at hab; omega
    _ ≤ ∑ x ∈ Finset.range (n + 1), f x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x

/-- The return probability `Pr(S_n = 0)` for the normalized Motzkin walk tends to `0`. -/
theorem probMotzkin_unboundedBridgeCount_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => (probMotzkinWalk.unboundedBridgeCount n : ℝ))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (probMotzkinWalk.unboundedBridgeCount n : ℝ) ≤
        ((2 * Real.sqrt 2) / 3) ^ n + Real.sqrt 2 / Real.sqrt (n : ℝ) := fun n hn => by
    rw [probMotzkin_unboundedBridgeCount_eq, ← walkTargetCount_zero_eq_unboundedBridgeCount,
      show (0 : ℤ) = (2 * (0 : ℕ) : ℤ) by simp, motzkin_walkTargetCount_even n 0]
    push_cast
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h3pos, (Finset.sum_filter_add_sum_filter_not (Finset.range (n / 2 + 1))
      (fun j => 4 * j < n)
      (fun j => (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ))).symm]
    have hsmall :
        (∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => 4 * j < n),
          (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ)) ≤
        ((2 * Real.sqrt 2) / 3) ^ n * (3 : ℝ) ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (ne_of_gt h3pos), mul_pow, mul_comm]
      have hterm : ∀ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => 4 * j < n),
          (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ) ≤
            (Real.sqrt 2) ^ n * (Nat.choose n (2 * j) : ℝ) := fun j hj => by
        have hj4 : 4 * j < n := (Finset.mem_filter.mp hj).2
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * (j : ℝ) + 1) :=
          Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        have hc_le : (Nat.choose (2 * j) j : ℝ) ≤ (4 : ℝ) ^ j :=
          le_trans (central_binomial_le_div_sqrt j) (div_le_self (by positivity) hsq1)
        have h4_le : (4 : ℝ) ^ j ≤ (Real.sqrt 2) ^ n := by
          have hsq : ((4 : ℝ) ^ j) ^ 2 ≤ ((Real.sqrt 2) ^ n) ^ 2 := by
            rw [show ((4 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (4 * j) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf,
              show ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n by
                rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]]
            exact pow_le_pow_right₀ (by norm_num) (le_of_lt hj4)
          nlinarith [sq_nonneg ((4 : ℝ) ^ j - (Real.sqrt 2) ^ n),
            pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) j, pow_nonneg (Real.sqrt_nonneg 2) n]
        have hcb : (Nat.choose (2 * j) (j + 0) : ℝ) ≤ (Real.sqrt 2) ^ n := by
          simpa using le_trans hc_le h4_le
        calc
          _ ≤ (Nat.choose n (2 * j) : ℝ) * (Real.sqrt 2) ^ n :=
                mul_le_mul_of_nonneg_left hcb (by positivity)
          _ = _ := mul_comm _ _
      have hsum_le : (∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => 4 * j < n),
            (Nat.choose n (2 * j) : ℝ)) ≤ (2 : ℝ) ^ n := by
        refine le_trans (sum_even_subset_le (Finset.filter_subset _ _)
          (fun x => (Nat.choose n x : ℝ)) (fun _ => by positivity)) ?_
        exact_mod_cast le_of_eq (Nat.sum_range_choose n)
      calc
        _ ≤ ∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => 4 * j < n),
              (Real.sqrt 2) ^ n * (Nat.choose n (2 * j) : ℝ) := Finset.sum_le_sum hterm
        _ = (Real.sqrt 2) ^ n * ∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => 4 * j < n),
              (Nat.choose n (2 * j) : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (Real.sqrt 2) ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hlarge :
        (∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => ¬ 4 * j < n),
          (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ)) ≤
        (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (3 : ℝ) ^ n := by
      have hterm : ∀ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => ¬ 4 * j < n),
          (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + 0) : ℝ) ≤
            (Real.sqrt 2 / Real.sqrt (n : ℝ)) *
              ((Nat.choose n (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j)) := fun j hj => by
        have hge : (n : ℝ) ≤ 4 * (j : ℝ) := by
          exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        have hsqrt_le : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt (2 * (j : ℝ) + 1) := by
          rw [← Real.sqrt_div (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
        have hpos_s : (0 : ℝ) < Real.sqrt (n : ℝ) / Real.sqrt 2 :=
          div_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
            (Real.sqrt_pos.mpr (by norm_num))
        have hcb : (Nat.choose (2 * j) (j + 0) : ℝ) ≤
            (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (2 * j) := by
          have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (4 : ℝ) ^ j by positivity)
            hpos_s hsqrt_le
          have hrew : (4 : ℝ) ^ j / (Real.sqrt (n : ℝ) / Real.sqrt 2) =
              (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (2 * j) := by
            rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
            field_simp
          simpa [hrew] using le_trans (central_binomial_le_div_sqrt j) h2
        calc
          _ ≤ (Nat.choose n (2 * j) : ℝ) *
                ((Real.sqrt 2 / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (2 * j)) :=
                mul_le_mul_of_nonneg_left hcb (by positivity)
          _ = _ := by ring
      have hsum_le :
          (∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => ¬ 4 * j < n),
            (Nat.choose n (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j)) ≤ (3 : ℝ) ^ n := by
        refine le_trans (sum_even_subset_le (Finset.filter_subset _ _)
          (fun x => (Nat.choose n x : ℝ) * (2 : ℝ) ^ x) (fun _ => by positivity)) ?_
        have hbin := add_pow (2 : ℝ) (1 : ℝ) n; norm_num at hbin
        rw [hbin]; exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
      calc
        _ ≤ ∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => ¬ 4 * j < n),
              (Real.sqrt 2 / Real.sqrt (n : ℝ)) *
                ((Nat.choose n (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j)) := Finset.sum_le_sum hterm
        _ = (Real.sqrt 2 / Real.sqrt (n : ℝ)) *
              ∑ j ∈ (Finset.range (n / 2 + 1)).filter (fun j => ¬ 4 * j < n),
                (Nat.choose n (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j) := by rw [← Finset.mul_sum]
        _ ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (3 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith
  have htend1 :
      Filter.Tendsto (fun n : ℕ => ((2 * Real.sqrt 2) / 3) ^ n) Filter.atTop (nhds 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    have hsq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : 2 * Real.sqrt 2 < 3 := by
      nlinarith [sq_nonneg (3 - 2 * Real.sqrt 2), Real.sqrt_nonneg 2]
    linarith
  have htend2 : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hinf := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hinf).const_mul (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend1.add htend2)
    (Filter.Eventually.of_forall fun n => by
      exact_mod_cast probMotzkinWalk.unboundedBridgeCount_nonneg n)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => hbound n hn⟩)

/-- For the normalized Motzkin walk (`probMotzkinWalk`), the joint bridge-and-exceedance
probability `Pr(S_n = 0 ∧ max_{k ≤ n} S_k > x σ √n)` tends to `0` for every `x`. -/
theorem probMotzkin_bridgeExceedingCount_tendsto_zero (x : ℝ) :
    Filter.Tendsto
      (fun n : ℕ =>
        (probMotzkinWalk.bridgeExceedingCount
          (x * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    probMotzkin_unboundedBridgeCount_tendsto_zero
    (Filter.Eventually.of_forall fun n => by
      exact_mod_cast probMotzkinWalk.bridgeExceedingCount_nonneg _ n)
    (Filter.Eventually.of_forall fun n => by
      exact_mod_cast probMotzkinWalk.bridgeExceedingCount_le_unbounded _ n)

/-- Refutation of Theorem 4 (`theo:stringrayleigh`, `rhbridge.tex:1540–1553`): for the
normalized zero-drift Motzkin walk (`probMotzkinWalk_standing_hypotheses`, with `P(1) = 1`,
`P'(1) = 0`, `σ = √(2/3)`), the literal joint probability
`Pr(S_n = 0 ∧ max_{0 ≤ k ≤ n} S_k > x σ √n)` tends to `0`, hence does not converge to
`exp(-2 x²)` for any `x`. -/
theorem theorem_stringrayleigh_false (x : ℝ) :
    ¬ Filter.Tendsto
      (fun n : ℕ =>
        (probMotzkinWalk.bridgeExceedingCount
          (x * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n : ℝ))
      Filter.atTop (nhds (Real.exp (-2 * x ^ 2))) := by
  intro htend
  have heq := tendsto_nhds_unique (probMotzkin_bridgeExceedingCount_tendsto_zero x) htend
  linarith [Real.exp_pos (-2 * x ^ 2)]

/-- Measure-theoretic form of the refutation of Theorem 4 (`theo:stringrayleigh`,
`rhbridge.tex:1540–1553`): on any measure space (in particular any probability space)
carrying `S` whose return-to-zero measures match `probMotzkinWalk`, the literal joint
probability `μ {ω | S n ω = 0 ∧ ∃ k ≤ n, x √(2/3) √n < S k ω}` tends to `0`, not
`exp(-2 x²)`. -/
theorem theorem_stringrayleigh_measure_false
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (S : ℕ → Ω → ℝ)
    (hbridge : ∀ n : ℕ, μ {ω | S n ω = 0} =
      ENNReal.ofReal (probMotzkinWalk.unboundedBridgeCount n : ℝ))
    (x : ℝ) :
    ¬ Filter.Tendsto
      (fun n : ℕ =>
        μ {ω | S n ω = 0 ∧
          ∃ k : Fin (n + 1), x * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ) < S k.1 ω})
      Filter.atTop
      (nhds (ENNReal.ofReal (Real.exp (-2 * x ^ 2)))) := by
  intro htend
  have htop : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (probMotzkinWalk.unboundedBridgeCount n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp probMotzkin_unboundedBridgeCount_tendsto_zero
  have htend0 : Filter.Tendsto
      (fun n : ℕ =>
        μ {ω | S n ω = 0 ∧
          ∃ k : Fin (n + 1), x * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ) < S k.1 ω})
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall fun n => by
        rw [← hbridge n]; exact MeasureTheory.measure_mono fun _ hω => hω.1)
  have heq := tendsto_nhds_unique htend0 htend
  exact ne_of_lt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) heq

/-! ### Section 6: Refutation of Theorem 5 (`theo:strong`) -/

/-- Refutation of the literal statement of Theorem 5 (`theo:strong`, `rhbridge.tex:1561–1578`):
the reversed inequality `Pr(sup_{k ≤ n} |S_k - B_k| ≤ C log n + x) ≤ K exp(-λ x)` cannot hold
for all `x > 0` on any probability space, because as `x → ∞` the left-hand side converges to `1`
while the right-hand side converges to `0`. -/
theorem theorem_strong_literal_false
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (n : ℕ) (S B : Fin (n + 1) → Ω → ℝ) (C K lam : ℝ) (hlam : 0 < lam) :
    ¬ ∀ x : ℝ, 0 < x →
      μ {ω | ∀ k : Fin (n + 1), |S k ω - B k ω| ≤ C * Real.log (n : ℝ) + x} ≤
        ENNReal.ofReal (K * Real.exp (-lam * x)) := by
  intro h
  let E : ℕ → Set Ω := fun m =>
    {ω | ∀ k : Fin (n + 1), |S k ω - B k ω| ≤ C * Real.log (n : ℝ) + ((m : ℝ) + 1)}
  have hmono : Monotone E := fun m₁ m₂ hm ω hω k => by
    have hm_r : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    linarith [hω k]
  have hunion : (⋃ m : ℕ, E m) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |S k ω - B k ω|)
    obtain ⟨m, hm⟩ := exists_nat_gt (M - C * Real.log (n : ℝ))
    exact ⟨m, fun k => by
      have hk := Finset.le_sup' (fun j : Fin (n + 1) => |S j ω - B j ω|) (Finset.mem_univ k)
      linarith⟩
  have htend1 : Filter.Tendsto (fun m : ℕ => μ (E m)) Filter.atTop (nhds 1) := by
    have hcont := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion, MeasureTheory.measure_univ] at hcont
    exact hcont
  have htend0 : Filter.Tendsto
      (fun m : ℕ => ENNReal.ofReal (K * Real.exp (-lam * ((m : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
    have hatBot : Filter.Tendsto (fun m : ℕ => -lam * ((m : ℝ) + 1))
        Filter.atTop Filter.atBot :=
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id).comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hexp0 : Filter.Tendsto (fun m : ℕ => K * Real.exp (-lam * ((m : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hatBot).const_mul K
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hexp0
  have hle : (1 : ENNReal) ≤ 0 :=
    le_of_tendsto_of_tendsto htend1 htend0
      (Filter.Eventually.of_forall fun m => h ((m : ℝ) + 1) (by positivity))
  exact absurd hle (by simp)

end

end Papers.arxiv_2506_02982
