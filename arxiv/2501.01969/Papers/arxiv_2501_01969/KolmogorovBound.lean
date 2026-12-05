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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01969.GameDeterminacy
import Papers.arxiv_2501_01969.Romashchenko
import Papers.arxiv_2501_01969.SimDecoders

/-!
# Kolmogorov Complexity Upper Bound (Theorem 1)

Formalizes the second half of Section 4 (`main.tex:545-588`) and **Theorem 1**
(, `main.tex:284-287`) of Alexander Kozachinskiy, Alexander Shen, and
Tomasz Steifer, *Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`).

Combining finite perfect-information determinacy (`GameDeterminacy`), the computable simulation
and description decoders (`SimDecoders`), and Romashchenko's typization inequality
(`Romashchenko.rom_gen`), we derive:

* `Papers.arxiv_2501_01969.thm_kolmogorov_tuple_all` and
  `Papers.arxiv_2501_01969.thm_kolmogorov_all`: smoothed-logarithm upper bound
  `T^(1 - 1/k) * C^(1/k) * (Real.log (N + 2) * Real.log (C + 2))^W` valid for all `N, T, C : ℕ`.
* `Papers.arxiv_2501_01969.thm_kolmogorov_tuple` and
  `Papers.arxiv_2501_01969.thm_kolmogorov`: **Theorem 1** (`main.tex:284-287`,
  ) with literal `(Real.log N * Real.log C)^W` under the sharp domain
  condition `1 < Real.log N * Real.log C` (cf. `thm_kolmogorov_small_counterexample` in
  `LowerBounds`).

## Main results

* `Papers.arxiv_2501_01969.thm_kolmogorov_all`: all-`(N, T, C)` smoothed-logarithm bound.
* `Papers.arxiv_2501_01969.thm_kolmogorov`: **Theorem 1** (`main.tex:284-287`,
  ).
* `Papers.arxiv_2501_01969.thm_kolmogorov_tuple`: tuple-conflict version of Theorem 1.
-/

public section

namespace Papers.arxiv_2501_01969

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable

/-! ### Tuple Injectivity, Conflict Bound, and Non-Termination (`main.tex:556-574`) -/

private theorem padded_index_lt_pow2 {k n t r θ : ℕ} (hr : r < 2 ^ t) (hθ : θ < k) :
    2 ^ n + r * k + θ < 2 ^ (n + t + k + 2) := by
  have h1 : 2 ^ n < 2 ^ (n + t + k + 1) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hk_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : (r + 1) * k ≤ 2 ^ t * 2 ^ k := Nat.mul_le_mul hr hk_pow.le
  have h3 : 2 ^ t * 2 ^ k ≤ 2 ^ (n + t + k + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : r * k + θ < (r + 1) * k := by
    rw [Nat.add_one_mul]; omega
  have h5 : 2 ^ (n + t + k + 2) = 2 ^ (n + t + k + 1) + 2 ^ (n + t + k + 1) := by
    rw [pow_succ, Nat.mul_two]
  omega

/-- Tuple injectivity (`main.tex:556-557`): distinct rounds `r₁ ≠ r₂ < 2^t` yield distinct
encoded conflict parallelepipeds `encPi`. -/
private theorem encPi_injective_rounds {k n t r₁ r₂ : ℕ} (hk : 0 < k)
    (hr₁ : r₁ < 2 ^ t) (hr₂ : r₂ < 2 ^ t) (hne : r₁ ≠ r₂)
    (prof₁ prof₂ : List (List Bool)) :
    encPi k [n + t + k + 2, 2 ^ n, r₁] prof₁ ≠ encPi k [n + t + k + 2, 2 ^ n, r₂] prof₂ := by
  set nHat := n + t + k + 2
  rw [encPi_eq_encSet, encPi_eq_encSet]
  intro heq
  have hPeq := encSet_injective heq
  let dummy : Fin k → (Fin nHat → Bool) := fun θ ↦ toFinBits nHat (2 ^ n + r₁ * k + θ.val)
  have hd1 : dummy ∈ parallelepiped (paddedDisapproving k nHat (2 ^ n) r₁ prof₁) :=
    mem_parallelepiped.mpr fun θ ↦
      mem_paddedDisapproving.mpr ⟨2 ^ n + r₁ * k + θ.val,
        mem_disapprovingAgents.mpr (Or.inr rfl), rfl⟩
  rw [hPeq] at hd1
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    mem_paddedDisapproving.mp (mem_parallelepiped.mp hd1 ⟨0, hk⟩)
  rw [mem_disapprovingAgents, Nat.add_zero] at hi_mem
  have hlt1 : 2 ^ n + r₁ * k < 2 ^ nHat := by
    simpa using padded_index_lt_pow2 (k := k) (n := n) (t := t) hr₁ hk
  have hlti : i < 2 ^ nHat := by
    rcases hi_mem with ⟨hltN, _⟩ | rfl
    · exact lt_trans hltN (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    · simpa using padded_index_lt_pow2 (k := k) (n := n) (t := t) hr₂ hk
  have hieq : i = 2 ^ n + r₁ * k := toFinBits_injOn hlti hlt1 hi_eq
  rcases hi_mem with ⟨hltN, _⟩ | rfl
  · omega
  · have hmul : r₂ * k = r₁ * k := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hk hmul).symm

/-- Every tuple `t₀ ∈ P^r` appears in strictly fewer than `2^c` earlier rounds `j < r` along any
valid simulation trace against a valid `2^c`-conflict Adversary (`main.tex:577`). -/
private theorem padded_tuple_hits_lt {k n t c l r : ℕ} (hk : 0 < k)
    (hr : r < 2 ^ t) {assoc : AdvAssoc} {tr : List (ℕ × ℕ)}
    (hadv : isValidWinningAdv k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l] assoc = true)
    (htr : isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true)
    {t₀ : Fin k → (Fin (n + t + k + 2) → Bool)}
    (ht₀ : t₀ ∈ parallelepiped (paddedDisapproving k (n + t + k + 2) (2 ^ n) r
      (lookupProf assoc (tr.map Prod.fst)))) :
    ((List.range r).filter fun j ↦
      memEncPi k [n + t + k + 2, 2 ^ n, j, encTuple t₀]
        (lookupProf assoc ((tr.take j).map Prod.fst))).length < 2 ^ c := by
  let nHat : ℕ := n + t + k + 2
  let hits := (List.range r).filter fun j ↦
    memEncPi k [nHat, 2 ^ n, j, encTuple t₀] (lookupProf assoc ((tr.take j).map Prod.fst))
  have htr_len : tr.length = r := isValidSimTrace_length htr
  by_cases hall_orig : ∀ θ : Fin k, ∃ i < 2 ^ n, toFinBits nHat i = t₀ θ
  · choose a ha_lt ha_eq using hall_orig
    -- Extend `tr.map Prod.fst` to a full choice sequence `seq ∈ allSeqs k (2^t)`.
    let seq : List ℕ := tr.map Prod.fst ++ List.replicate (2 ^ t - r) 0
    have hseq_mem : seq ∈ allSeqs k (2 ^ t) := by
      refine mem_allSeqs.mpr ⟨by simp [seq, htr_len, Nat.le_of_lt hr], fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨st, hst, rfl⟩
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hst
        have hjr : j < r := by omega
        have hstep := isValidSimTrace_step htr hjr
        have hg : tr.getD j (0, 0) = st := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hget]
        rw [hg] at hstep
        exact isCanonicalStep_lt hstep
      · have hx0 : x = 0 := (List.mem_replicate.mp h2).2
        omega
    let tup : List ℕ := List.ofFn a
    have htup_mem : tup ∈ allSeqs (2 ^ n) k := by
      refine mem_allSeqs.mpr ⟨by simp [tup], fun x hx ↦ ?_⟩
      rcases List.mem_ofFn.mp hx with ⟨θ, rfl⟩
      exact ha_lt θ
    have hseq_take : ∀ j ≤ r, seq.take j = (tr.take j).map Prod.fst := by
      intro j hj
      have hlen_m : (tr.map Prod.fst).length = r := by simp [htr_len]
      rw [show seq = tr.map Prod.fst ++ List.replicate (2 ^ t - r) 0 from rfl,
        List.take_append_of_le_length (by omega), List.map_take]
    have hconf_bound : ((List.range (2 ^ t)).filter fun j ↦
        (List.range k).all fun θ ↦
          disapproves (lookupProf assoc (seq.take j)) (tup.getD θ 0) θ).length ≤ 2 ^ c :=
      isValidWinningAdv_conf hadv hseq_mem htup_mem
    have hdis_of_mem : ∀ (j : ℕ) (hj : j ≤ r),
        t₀ ∈ parallelepiped (paddedDisapproving k nHat (2 ^ n) j
          (lookupProf assoc ((tr.take j).map Prod.fst))) →
        (List.range k).all (fun θ ↦
          disapproves (lookupProf assoc (seq.take j)) (tup.getD θ 0) θ) = true := by
      intro j hj hmemP
      rw [hseq_take j hj, List.all_eq_true]
      intro θ hθ
      have hθlt : θ < k := List.mem_range.mp hθ
      obtain ⟨i, hi_mem, hi_eq⟩ :=
        mem_paddedDisapproving.mp (mem_parallelepiped.mp hmemP ⟨θ, hθlt⟩)
      rw [mem_disapprovingAgents] at hi_mem
      have hlt_a : a ⟨θ, hθlt⟩ < 2 ^ nHat :=
        lt_trans (ha_lt ⟨θ, hθlt⟩) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
      have hlt_i : i < 2 ^ nHat := by
        rcases hi_mem with ⟨hltN, _⟩ | rfl
        · exact lt_trans hltN (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
        · exact padded_index_lt_pow2 (k := k) (n := n) (t := t) (lt_of_le_of_lt hj hr) hθlt
      have hieq : i = a ⟨θ, hθlt⟩ :=
        toFinBits_injOn hlt_i hlt_a (hi_eq.trans (ha_eq ⟨θ, hθlt⟩).symm)
      have htupeq : tup.getD θ 0 = a ⟨θ, hθlt⟩ := by
        simp [tup, List.getD_eq_getElem?_getD, hθlt]
      rw [htupeq, ← hieq]
      rcases hi_mem with ⟨_, hdis⟩ | rfl
      · exact hdis
      · have := ha_lt ⟨θ, hθlt⟩; omega
    have hr_in : r ∈ ((List.range (2 ^ t)).filter fun j ↦
        (List.range k).all fun θ ↦
          disapproves (lookupProf assoc (seq.take j)) (tup.getD θ 0) θ).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨hr, hdis_of_mem r le_rfl ?_⟩
      simpa [List.take_of_length_le htr_len.le] using ht₀
    have hnd_hits : hits.Nodup := List.nodup_range.filter _
    have hnd_all : ((List.range (2 ^ t)).filter fun j ↦
        (List.range k).all fun θ ↦
          disapproves (lookupProf assoc (seq.take j)) (tup.getD θ 0) θ).Nodup :=
      List.nodup_range.filter _
    have hlt_card : hits.toFinset.card <
        ((List.range (2 ^ t)).filter fun j ↦
          (List.range k).all fun θ ↦
            disapproves (lookupProf assoc (seq.take j)) (tup.getD θ 0) θ).toFinset.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro j hj
        simp only [hits, List.mem_toFinset, List.mem_filter, List.mem_range] at hj ⊢
        refine ⟨lt_trans hj.1 hr, hdis_of_mem j (Nat.le_of_lt hj.1) ?_⟩
        exact memEncPi_encTuple_iff.mp hj.2
      · intro heq
        rw [← heq] at hr_in
        simp only [hits, List.mem_toFinset, List.mem_filter, List.mem_range] at hr_in
        exact Nat.lt_irrefl r hr_in.1
    rw [List.toFinset_card_of_nodup hnd_hits, List.toFinset_card_of_nodup hnd_all] at hlt_card
    change hits.length < 2 ^ c
    omega
  · push Not at hall_orig
    obtain ⟨θ₀, hθ₀⟩ := hall_orig
    have hdum : t₀ θ₀ = toFinBits nHat (2 ^ n + r * k + θ₀.val) := by
      obtain ⟨i, hi_mem, hi_eq⟩ := mem_paddedDisapproving.mp (mem_parallelepiped.mp ht₀ θ₀)
      rw [mem_disapprovingAgents] at hi_mem
      rcases hi_mem with ⟨hltN, _⟩ | rfl
      · exact absurd hi_eq (hθ₀ i hltN)
      · exact hi_eq.symm
    have hempty : hits = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hjr : j < r := List.mem_range.mp hj
      intro hmem
      have hjP := memEncPi_encTuple_iff.mp hmem
      obtain ⟨i, hi_mem, hi_eq⟩ := mem_paddedDisapproving.mp (mem_parallelepiped.mp hjP θ₀)
      rw [mem_disapprovingAgents] at hi_mem
      rcases hi_mem with ⟨hltN, _⟩ | rfl
      · exact hθ₀ i hltN hi_eq
      · have hltj := padded_index_lt_pow2 (k := k) (n := n) (t := t) (lt_trans hjr hr) θ₀.isLt
        have hltr := padded_index_lt_pow2 (k := k) (n := n) (t := t) hr θ₀.isLt
        have heq := toFinBits_injOn hltj hltr (hi_eq.trans hdum)
        have hmul : j * k = r * k := by omega
        have := Nat.eq_of_mul_eq_mul_right hk hmul
        omega
    change hits.length < 2 ^ c
    rw [hempty, List.length_nil]
    exact Nat.two_pow_pos c

/-- Non-termination (`main.tex:567`): the canonical simulation against a valid winning Adversary
forcing dissatisfaction `≥ 2^l` cannot complete all `2^t` rounds. -/
private theorem not_exists_full_simTrace {k n t c l : ℕ} (hk : 0 < k) {assoc : AdvAssoc}
    (hadv : isValidWinningAdv k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l] assoc = true) :
    ¬ ∃ tr : List (ℕ × ℕ), isValidSimTrace k [n, t, c, l, 2 ^ t] (assoc, tr) = true := by
  rintro ⟨tr, htr⟩
  set nHat := n + t + k + 2
  have htr_len : tr.length = 2 ^ t := isValidSimTrace_length htr
  let seq : List ℕ := tr.map Prod.fst
  have hseq_mem : seq ∈ allSeqs k (2 ^ t) := by
    refine mem_allSeqs.mpr ⟨by simp [seq, htr_len], fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨st, hst, rfl⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hst
    have hjT : j < 2 ^ t := by omega
    have hstep := isValidSimTrace_step htr hjT
    have hg : tr.getD j (0, 0) = st := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hget]
    rw [hg] at hstep
    exact isCanonicalStep_lt hstep
  -- Obtain an original agent `i < 2^n` dissatisfied in at least `2^l` rounds.
  obtain ⟨i, hiN, hdis_ge⟩ := isValidWinningAdv_win hadv hseq_mem
  let disRounds : Finset ℕ := ((List.range (2 ^ t)).filter fun r ↦
    disapproves (lookupProf assoc (seq.take r)) i (seq.getD r 0)).toFinset
  have hdis_card : 2 ^ l ≤ disRounds.card := by
    have hnd : ((List.range (2 ^ t)).filter fun r ↦
        disapproves (lookupProf assoc (seq.take r)) i (seq.getD r 0)).Nodup :=
      List.nodup_range.filter _
    rwa [List.toFinset_card_of_nodup hnd]
  let f : ℕ → ℕ := fun r ↦ encPi k [nHat, 2 ^ n, r] (lookupProf assoc (seq.take r))
  have hfinj : Set.InjOn f (disRounds : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe] at hr₁ hr₂
    simp only [disRounds, List.mem_toFinset, List.mem_filter, List.mem_range] at hr₁ hr₂
    by_contra hne
    exact encPi_injective_rounds hk hr₁.1 hr₂.1 hne _ _ heq
  have hsub : (f '' (disRounds : Set ℕ)) ⊆
      {u | (condUniversal (encode (toBits nHat i))).ecomplexity u < (l : ℕ)} := by
    rintro u ⟨r, hr, rfl⟩
    rw [Finset.mem_coe] at hr
    simp only [disRounds, List.mem_toFinset, List.mem_filter, List.mem_range] at hr
    rw [Set.mem_ofPred_eq, ← natCast_Kcond]
    have hgood := isCanonicalStep_good (isValidSimTrace_step htr hr.1)
    have htake : (tr.take r).map Prod.fst = seq.take r := by
      simp [seq, List.map_take]
    have hθeq : (tr.getD r (0, 0)).1 = seq.getD r 0 := by
      have hrtr : r < tr.length := by omega
      simp [seq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrtr]
    rw [htake, hθeq] at hgood
    have hKlt := optGoodAtFuel_iff.mp ⟨(tr.getD r (0, 0)).2, hgood⟩ i
      (mem_disapprovingAgents.mpr (Or.inl ⟨hiN, hr.2⟩))
    exact_mod_cast hKlt
  have henc : (2 ^ l : ENat) < (2 ^ l : ENat) := by
    calc
      (2 ^ l : ENat) ≤ (disRounds.card : ENat) := by exact_mod_cast hdis_card
      _ = (disRounds : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard disRounds).symm
      _ = (f '' (disRounds : Set ℕ)).encard := (hfinj.encard_image).symm
      _ ≤ {u | (condUniversal (encode (toBits nHat i))).ecomplexity u < (l : ℕ)}.encard :=
        Set.encard_le_encard hsub
      _ < 2 ^ l := (condUniversal (encode (toBits nHat i))).encard_setOf_ecomplexity_lt l
  exact lt_irrefl _ henc

/-- Existence of a diverging round `r < 2^t` where every option `θ : Fin k` has a disapproving
agent `x_θ ∈ S^r_θ` with `l ≤ C(P^r | x_θ)` (`main.tex:570`). -/
private theorem exists_diverging_round {k n t c l : ℕ} (hk : 0 < k) {assoc : AdvAssoc}
    (hadv : isValidWinningAdv k [2 ^ n, 2 ^ t, 2 ^ c, 2 ^ l] assoc = true) :
    ∃ r < 2 ^ t, ∃ tr : List (ℕ × ℕ),
      isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true ∧
      ∃ x : Fin k → (Fin (n + t + k + 2) → Bool),
        x ∈ parallelepiped (paddedDisapproving k (n + t + k + 2) (2 ^ n) r
          (lookupProf assoc (tr.map Prod.fst))) ∧
        ∀ θ : Fin k,
          l ≤ Kcond (encSet (parallelepiped (paddedDisapproving k (n + t + k + 2) (2 ^ n) r
            (lookupProf assoc (tr.map Prod.fst))))) (encStr (x θ)) := by
  classical
  have hnoT := not_exists_full_simTrace hk hadv
  have hex_bad : ∃ m : ℕ, ¬ ∃ tr : List (ℕ × ℕ),
      isValidSimTrace k [n, t, c, l, m] (assoc, tr) = true := ⟨2 ^ t, hnoT⟩
  let m := Nat.find hex_bad
  have hm_spec : ¬ ∃ tr, isValidSimTrace k [n, t, c, l, m] (assoc, tr) = true :=
    Nat.find_spec hex_bad
  have hm_le : m ≤ 2 ^ t := Nat.find_min' hex_bad hnoT
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    exact hm_spec ⟨[], isValidSimTrace_nil k n t c l assoc⟩
  let r := m - 1
  have hr_lt : r < 2 ^ t := by omega
  have hr_m : r + 1 = m := by omega
  have hr_good : ∃ tr, isValidSimTrace k [n, t, c, l, r] (assoc, tr) = true := by
    by_contra hbad
    have := Nat.find_min hex_bad (show r < m by omega)
    exact this hbad
  obtain ⟨tr, htr⟩ := hr_good
  set nHat := n + t + k + 2
  set prof := lookupProf assoc (tr.map Prod.fst)
  have hno_opt : ∀ θ : Fin k, ¬ ∃ f : ℕ,
      optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θ.val, f] prof = true := by
    intro θ ⟨f₀, hf₀⟩
    have hex_f : ∃ f : ℕ, ∃ θ' < k,
        optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θ', f] prof = true :=
      ⟨f₀, θ.val, θ.isLt, hf₀⟩
    let fMin := Nat.find hex_f
    have hfMin_spec : ∃ θ' < k,
        optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θ', fMin] prof = true :=
      Nat.find_spec hex_f
    let θMin := Nat.find hfMin_spec
    have hθMin_spec : θMin < k ∧
        optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θMin, fMin] prof
          = true :=
      Nat.find_spec hfMin_spec
    have hcanon : isCanonicalStep k [nHat, 2 ^ n, l, r, θMin, fMin] prof = true := by
      refine isCanonicalStep_of_min hθMin_spec.1 hθMin_spec.2 (fun f' hf' θ' hθ' ↦ ?_)
        (fun θ' hθ' ↦ ?_)
      · cases h : optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θ', f'] prof
        · rfl
        · exact absurd ⟨θ', hθ', h⟩ (Nat.find_min hex_f hf')
      · cases h : optGoodAtFuel k [nHat, 2 ^ n, l, r, encPi k [nHat, 2 ^ n, r] prof, θ', fMin] prof
        · rfl
        · exact absurd ⟨lt_trans hθ' hθMin_spec.1, h⟩ (Nat.find_min hfMin_spec hθ')
    have hnext := isValidSimTrace_append_of_step htr hcanon
    rw [hr_m] at hnext
    exact hm_spec ⟨tr ++ [(θMin, fMin)], hnext⟩
  have hcoord : ∀ θ : Fin k, ∃ u ∈ disapprovingAgents k (2 ^ n) r θ.val prof,
      l ≤ Kcond (encSet (parallelepiped (paddedDisapproving k nHat (2 ^ n) r prof)))
        (encStr (toFinBits nHat u)) := by
    intro θ
    have hnot := hno_opt θ
    rw [optGoodAtFuel_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu, hle⟩ := hnot
    rw [encPi_eq_encSet, ← encStr_toFinBits] at hle
    exact ⟨u, hu, hle⟩
  choose ufun hufun_mem hufun_K using hcoord
  refine ⟨r, hr_lt, tr, htr, fun θ ↦ toFinBits nHat (ufun θ),
    mem_parallelepiped.mpr fun θ ↦ mem_paddedDisapproving.mpr ⟨ufun θ, hufun_mem θ, rfl⟩,
    fun θ ↦ hufun_K θ⟩

/-! ### Power-of-Two Upper Bound (`main.tex:579-585`) -/

private theorem log_two_ge_half' : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  calc
    (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

private theorem size_le_four_log {M : ℕ} (hM : 2 ≤ M) :
    (M.size : ℝ) ≤ 4 * Real.log (M : ℝ) := by
  have hlog2 := log_two_ge_half'
  have hlogM : (1 : ℝ) / 2 ≤ Real.log (M : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hlog_pow := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hlog_pow
  have hnatlog : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by nlinarith
  have hsize : (M.size : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by
    exact_mod_cast Nat.size_le_log_two_add_one M
  linarith

/-- Power-of-two upper bound on `minTupleDissat k (2^n) (2^t) (2^c) hk` (`main.tex:581-585`). -/
private theorem minTupleDissat_pow2_bound {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n t c : ℕ,
      (minTupleDissat k (2 ^ n) (2 ^ t) (2 ^ c) hk : ℝ) ≤
        ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) *
          ((n + t + c + 2 : ℕ) : ℝ) ^ A := by
  obtain ⟨Γ, hΓpos, hrom⟩ := rom_gen hk
  obtain ⟨c₁, hc₁⟩ := exists_ecomplexity_universal_le_of_partrec (partrec_decSet k)
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ (partrec₂_decIrr k)
  let K₀ : ℕ := 14 + k + 4 + c₂ + 2
  let B : ℝ := 48 * ((k : ℝ) + 1) + 2 * (((k : ℝ) + 1) * (4 + (c₁ : ℝ) + (c₂ : ℝ))) +
    Γ * (2 * Real.log (K₀ : ℝ) + 1) + 2 * (k : ℝ)
  have hBpos : 0 < B := by
    have hK0_ge : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 2 ≤ K₀ by omega)
    have hlogK0 : 0 ≤ Real.log (K₀ : ℝ) := Real.log_nonneg (by linarith)
    positivity
  let A : ℝ := (B / (k : ℝ)) * Real.log 2 + 1
  have hA_ge : 1 ≤ A := by
    have hlog2 := log_two_ge_half'
    have : 0 ≤ (B / (k : ℝ)) * Real.log 2 := by positivity
    linarith
  refine ⟨A, hA_ge, fun n t c ↦ ?_⟩
  set D := minTupleDissat k (2 ^ n) (2 ^ t) (2 ^ c) hk
  by_cases hD0 : D = 0
  · rw [hD0, Nat.cast_zero]; positivity
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  let l : ℕ := Nat.log 2 D
  have h2l_le_D : 2 ^ l ≤ D := Nat.pow_log_le_self 2 hD0
  have hD_lt : D < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two D
  have hl_le_t : l ≤ t := by
    have hD_le_T : D ≤ 2 ^ t := minTupleDissat_le_rounds hk
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (h2l_le_D.trans hD_le_T)
  obtain ⟨τ, hτ_valid, hτ_win⟩ := exists_winning_adv_of_minTupleDissat_pos hk hDpos
  obtain ⟨code, hcode_mem, hadv⟩ := exists_mem_findAdvCode_of_adv hk hτ_valid (fun θ ↦ by
    obtain ⟨i, hi⟩ := hτ_win θ; exact ⟨i, h2l_le_D.trans hi⟩)
  set assoc := (decode (α := AdvAssoc) code).getD []
  let nHat := n + t + k + 2
  obtain ⟨r, hr_lt, tr, htr, x, hxP, hx_K⟩ := exists_diverging_round hk hadv
  let prof := lookupProf assoc (tr.map Prod.fst)
  let U := paddedDisapproving k nHat (2 ^ n) r prof
  let P := parallelepiped U
  set S : ℕ := n + t + c + 2
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; omega
  have hlogS_ge : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    log_two_ge_half'.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS_ge2))
  have hpack_le : (packNats [n, t, c, l]).length ≤ 12 * S.size + 4 := by
    rw [length_packNats]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := Nat.size_le_size (show n ≤ S by dsimp only [S]; omega)
    have h2 := Nat.size_le_size (show t ≤ S by dsimp only [S]; omega)
    have h3 := Nat.size_le_size (show c ≤ S by dsimp only [S]; omega)
    have h4 := Nat.size_le_size (show l ≤ S by dsimp only [S]; omega)
    have h1' := Nat.size_le_self n.size
    have h2' := Nat.size_le_self t.size
    have h3' := Nat.size_le_self c.size
    have h4' := Nat.size_le_self l.size
    omega
  -- Upper bound on `K (encSet P)` via `decSet`.
  have hK_P : K (encSet P) ≤ t + 12 * S.size + 4 + c₁ := by
    have hmem := decSet_sound hcode_mem htr
    have he := hc₁ (packNats [n, t, c, l] ++ r.bits) _ hmem
    rw [encPi_eq_encSet, ← natCast_K] at he
    have hnat : K (encSet P) ≤ (packNats [n, t, c, l] ++ r.bits).length + c₁ := by exact_mod_cast he
    have hr_sz : r.size ≤ t := Nat.size_le.mpr hr_lt
    have hlen : (packNats [n, t, c, l] ++ r.bits).length =
        (packNats [n, t, c, l]).length + r.size := by
      simp [Nat.size_eq_bits_len]
    omega
  -- Upper bound on `irregularity P` via `decIrr`.
  have hirr_P : irregularity P ≤ c + 12 * S.size + 4 + c₂ := by
    rw [irregularity_le_iff]
    intro t₀ ht₀
    have hmemPi : memEncPi k [nHat, 2 ^ n, r, encTuple t₀] prof = true :=
      memEncPi_encTuple_iff.mpr ht₀
    have hmem := decIrr_sound hr_lt hcode_mem htr hmemPi
    set idx := ((List.range r).filter fun j ↦
      memEncPi k [nHat, 2 ^ n, j, encTuple t₀]
        (lookupProf assoc ((tr.take j).map Prod.fst))).length
    have hidx_lt : idx < 2 ^ c := padded_tuple_hits_lt hk hr_lt hadv htr ht₀
    have he := hc₂ (encTuple t₀) (packNats [n, t, c, l] ++ idx.bits) _ hmem
    rw [encPi_eq_encSet, ← natCast_Kcond] at he
    have hnat : Kcond (encSet P) (encTuple t₀) ≤
        (packNats [n, t, c, l] ++ idx.bits).length + c₂ := by exact_mod_cast he
    have hidx_sz : idx.size ≤ c := Nat.size_le.mpr hidx_lt
    have hlen : (packNats [n, t, c, l] ++ idx.bits).length =
        (packNats [n, t, c, l]).length + idx.size := by
      simp [Nat.size_eq_bits_len]
    omega
  -- Apply Romashchenko's typization inequality (`rom_gen`).
  have hrom_x := hrom U x hxP
  have hkl_le : ((k * l : ℕ) : ℝ) ≤ ((∑ j : Fin k, Kcond (encSet P) (encStr (x j)) : ℕ) : ℝ) := by
    have hnat : k * l ≤ ∑ j : Fin k, Kcond (encSet P) (encStr (x j)) := by
      calc
        k * l = ∑ _j : Fin k, l := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j : Fin k, Kcond (encSet P) (encStr (x j)) := Finset.sum_le_sum fun j _ ↦ hx_K j
    exact_mod_cast hnat
  have hlog_arg : Real.log ((irregularity P + nHat : ℕ) : ℝ) ≤
      (2 * Real.log (K₀ : ℝ) + 1) * Real.log (S : ℝ) := by
    have hSsz : S.size ≤ S := Nat.size_le_self S
    have harg_le : irregularity P + nHat ≤ K₀ * S := by
      have h1 : irregularity P + nHat ≤ S + 12 * S + 4 + c₂ + (S + k) := by
        dsimp only [nHat, S]; omega
      have h2 : S + 12 * S + 4 + c₂ + (S + k) ≤ K₀ * S := by
        have hK : K₀ = 14 + k + 4 + c₂ + 2 := rfl
        have hS1 : 1 ≤ S := by omega
        have hc : (4 + c₂ + k) * 1 ≤ (4 + c₂ + k) * S := Nat.mul_le_mul_left _ hS1
        have hexp : K₀ * S = 14 * S + (4 + c₂ + k) * S + 2 * S := by rw [hK]; ring
        omega
      exact h1.trans h2
    have hirr_pos : 0 < irregularity P + nHat := by
      have := irregularity_ge_two (⟨x, hxP⟩ : P.Nonempty); omega
    have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
    have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
    have hle1 := Real.log_le_log (by exact_mod_cast hirr_pos)
      (by exact_mod_cast harg_le : ((irregularity P + nHat : ℕ) : ℝ) ≤ (K₀ : ℝ) * (S : ℝ))
    rw [Real.log_mul hK0_pos.ne' hS_pos.ne'] at hle1
    have hK0_ge : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 2 ≤ K₀ by omega)
    have hlogK0_nn : 0 ≤ Real.log (K₀ : ℝ) := Real.log_nonneg (by linarith)
    nlinarith
  have hSszR : (S.size : ℝ) ≤ 4 * Real.log (S : ℝ) := size_le_four_log hS_ge2
  have hK_PR : (K (encSet P) : ℝ) ≤ (t : ℝ) + 12 * (S.size : ℝ) + 4 + (c₁ : ℝ) := by
    exact_mod_cast hK_P
  have hirr_PR : (irregularity P : ℝ) ≤ (c : ℝ) + 12 * (S.size : ℝ) + 4 + (c₂ : ℝ) := by
    exact_mod_cast hirr_P
  have hkl1_le : (k : ℝ) * ((l : ℝ) + 1) ≤
      ((k - 1 : ℕ) : ℝ) * (t : ℝ) + (c : ℝ) + B * Real.log (S : ℝ) := by
    have hk_sub_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk_sub_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((k - 1 : ℕ) : ℝ) * (K (encSet P) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (t : ℝ) + ((k : ℝ) * (12 * (S.size : ℝ) + 4 + (c₁ : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hK_PR hk_sub_nn
      have hnn : (0 : ℝ) ≤ 12 * (S.size : ℝ) + 4 + (c₁ : ℝ) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_right hk_sub_le hnn
      linarith
    have h2 : ((k : ℝ) + 1) * (12 * (S.size : ℝ)) ≤ 48 * ((k : ℝ) + 1) * Real.log (S : ℝ) := by
      have hnn : (0 : ℝ) ≤ 12 * ((k : ℝ) + 1) := by positivity
      nlinarith
    have h3 : ((k : ℝ) + 1) * (4 + (c₁ : ℝ) + (c₂ : ℝ)) ≤
        2 * (((k : ℝ) + 1) * (4 + (c₁ : ℝ) + (c₂ : ℝ))) * Real.log (S : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * (4 + (c₁ : ℝ) + (c₂ : ℝ)) := by positivity
      nlinarith
    have h4 : (k : ℝ) ≤ 2 * (k : ℝ) * Real.log (S : ℝ) := by
      have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h5 : Γ * Real.log ((irregularity P + nHat : ℕ) : ℝ) ≤
        Γ * (2 * Real.log (K₀ : ℝ) + 1) * Real.log (S : ℝ) := by
      nlinarith
    have hkl_cast : ((k * l : ℕ) : ℝ) = (k : ℝ) * (l : ℝ) := by rw [Nat.cast_mul]
    rw [hkl_cast] at hkl_le
    have hterm_c : (k : ℝ) * (4 + (c₁ : ℝ)) + (4 + (c₂ : ℝ)) ≤
        ((k : ℝ) + 1) * (4 + (c₁ : ℝ) + (c₂ : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hc1_nn : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
      have hc2_nn : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
      nlinarith
    dsimp only [B]
    linarith
  -- Exponentiate base 2 to bound `D < 2^(l + 1)`.
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl1_le : (l : ℝ) + 1 ≤
      (1 - 1 / (k : ℝ)) * (t : ℝ) + (1 / (k : ℝ)) * (c : ℝ) + (B / (k : ℝ)) * Real.log (S : ℝ) := by
    have hdiv := (le_div_iff₀ hk_posR).mpr (by linarith : ((l : ℝ) + 1) * (k : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (t : ℝ) + (c : ℝ) + B * Real.log (S : ℝ))
    have hsub : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
      field_simp [hk_posR.ne']
    calc
      (l : ℝ) + 1 ≤ (((k - 1 : ℕ) : ℝ) * (t : ℝ) + (c : ℝ) + B * Real.log (S : ℝ)) / (k : ℝ) :=
        hdiv
      _ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) * (t : ℝ) + (1 / (k : ℝ)) * (c : ℝ) +
            (B / (k : ℝ)) * Real.log (S : ℝ) := by
          field_simp [hk_posR.ne']
      _ = (1 - 1 / (k : ℝ)) * (t : ℝ) + (1 / (k : ℝ)) * (c : ℝ) +
            (B / (k : ℝ)) * Real.log (S : ℝ) := by
          rw [hsub]
  have hD_le_pow : (D : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) + 1) := by
    have hnat : (D : ℝ) ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast hD_lt.le
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (l + 1),
      Nat.cast_add, Nat.cast_one] at hnat
    exact hnat
  have hpow_mono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl1_le
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hrpow_split :
      (2 : ℝ) ^ ((1 - 1 / (k : ℝ)) * (t : ℝ) + (1 / (k : ℝ)) * (c : ℝ) +
          (B / (k : ℝ)) * Real.log (S : ℝ)) =
      ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) *
        (S : ℝ) ^ ((B / (k : ℝ)) * Real.log 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    congr 1
    · congr 1
      · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) t,
          ← Real.rpow_mul (by norm_num), mul_comm]
      · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) c,
          ← Real.rpow_mul (by norm_num), mul_comm]
    · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hS_pos]
      congr 1; ring
  have hSA : (S : ℝ) ^ ((B / (k : ℝ)) * Real.log 2) ≤ (S : ℝ) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1 (by dsimp only [A]; linarith)
  calc
    (D : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) + 1) := hD_le_pow
    _ ≤ ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) *
          (S : ℝ) ^ ((B / (k : ℝ)) * Real.log 2) := hpow_mono.trans_eq hrpow_split
    _ ≤ ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) *
          (S : ℝ) ^ A := by gcongr

/-! ### Reduction to Arbitrary `(N, T, C)` and Theorem 1 (`main.tex:284-287`, `548-588`) -/

private theorem two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ (Nat.clog 2 m) ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hcpos : 1 ≤ Nat.clog 2 m := by
      have hne : Nat.clog 2 m ≠ 0 := by
        intro h0
        have := Nat.le_pow_clog Nat.one_lt_two m
        rw [h0, pow_zero] at this; omega
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hge
      omega
    have hpow : 2 ^ (Nat.clog 2 m) = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcpos, pow_succ']
    omega

private theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1

/-- Smoothed-logarithm version of **Theorem 1** in tuple `C`-conflict perpetual voting, valid for
all `k ≥ 1` and all `N, T, C : ℕ` without any small-parameter restriction. -/
theorem thm_kolmogorov_tuple_all {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N T C : ℕ,
      ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W) := by
  obtain ⟨A, hA1, hpow2⟩ := minTupleDissat_pow2_bound hk
  have hlog3 : (1 : ℝ) < Real.log 3 := log_three_gt_one
  have hlog3_sq : (1 : ℝ) < Real.log 3 * Real.log 3 := by nlinarith
  have hlog_base_pos : 0 < Real.log (Real.log 3 * Real.log 3) := Real.log_pos hlog3_sq
  let Kconst : ℝ := 2 * (25 * ((k : ℝ) + 2)) ^ A
  have hKconst_ge1 : 1 ≤ Kconst := by
    have hbase : (1 : ℝ) ≤ 25 * ((k : ℝ) + 2) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    have := Real.one_le_rpow hbase (by linarith : (0 : ℝ) ≤ A)
    dsimp only [Kconst]; linarith
  let B : ℝ := Real.log Kconst / Real.log (Real.log 3 * Real.log 3)
  have hB_nn : 0 ≤ B := div_nonneg (Real.log_nonneg hKconst_ge1) hlog_base_pos.le
  refine ⟨A + B, by linarith, fun N T C ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_strategy_minTupleDissat (k := k) (N := N) (T := T) (C := C) hk
  refine ⟨σ, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff] at hσ ⊢
  intro S hS i
  have hbase_le := hσ S hS i
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hN1 : 1 ≤ N := hNpos
  have hN2_ge3 : (3 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 2 by omega)
  have hC2_ge2 : (2 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ C + 2 by omega)
  have hlogN2_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
    lt_trans (by norm_num : (0 : ℝ) < 1) (hlog3.trans_le (Real.log_le_log (by norm_num) hN2_ge3))
  have hlogC2_pos : 0 < Real.log ((C + 2 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (log_two_ge_half'.trans (Real.log_le_log (by norm_num) hC2_ge2))
  by_cases hT0 : T = 0
  · subst hT0
    have hD0 : minTupleDissat k N 0 C hk = 0 :=
      Nat.eq_zero_of_le_zero (minTupleDissat_le_rounds hk)
    rw [hD0, Nat.cast_zero] at hbase_le
    exact hbase_le.trans (by positivity)
  by_cases hC0 : C = 0
  · subst hC0
    have hD0 : minTupleDissat k N T 0 hk = 0 := minTupleDissat_zero_conflict hk
    rw [hD0, Nat.cast_zero] at hbase_le
    exact hbase_le.trans (by positivity)
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC2_ge3 : (3 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ C + 2 by omega)
  set L : ℝ := Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)
  have hlogN2_gt1 : 1 < Real.log ((N + 2 : ℕ) : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) hN2_ge3)
  have hlogC2_gt1 : 1 < Real.log ((C + 2 : ℕ) : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) hC2_ge3)
  have hL_ge : Real.log 3 * Real.log 3 ≤ L :=
    mul_le_mul (Real.log_le_log (by norm_num) hN2_ge3) (Real.log_le_log (by norm_num) hC2_ge3)
      (by linarith) (by linarith)
  have hL_pos : 0 < L := lt_trans (by linarith) (lt_of_lt_of_le hlog3_sq hL_ge)
  -- Horizon reduction `T₀ = min T (C * N ^ k)` and power-of-two rounding.
  let T₀ := min T (C * N ^ k)
  have hT₀_pos : 1 ≤ T₀ := le_min hT1 (Nat.mul_pos hC1 (pow_pos hNpos k))
  have hT₀_le_T : T₀ ≤ T := min_le_left _ _
  have hT₀_le_CNk : T₀ ≤ C * N ^ k := min_le_right _ _
  let n := Nat.clog 2 N
  let t := Nat.clog 2 T₀
  let c := Nat.clog 2 C
  have hN_le : N ≤ 2 ^ n := Nat.le_pow_clog Nat.one_lt_two N
  have hT₀_le : T₀ ≤ 2 ^ t := Nat.le_pow_clog Nat.one_lt_two T₀
  have hC_le : C ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two C
  have hD_le : minTupleDissat k N T C hk ≤ minTupleDissat k (2 ^ n) (2 ^ t) (2 ^ c) hk :=
    (minTupleDissat_le_min_T hk).trans (minTupleDissat_mono hk hN_le hT₀_le hC_le)
  have h2t_le : ((2 ^ t : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    have hnat : 2 ^ t ≤ 2 * T :=
      (two_pow_clog_le_two_mul hT₀_pos).trans (Nat.mul_le_mul_left 2 hT₀_le_T)
    exact_mod_cast hnat
  have h2c_le : ((2 ^ c : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by
    exact_mod_cast two_pow_clog_le_two_mul hC1
  have ht_le : t ≤ c + k * n := by
    have h1 : T₀ ≤ 2 ^ (c + k * n) := by
      calc
        T₀ ≤ C * N ^ k := hT₀_le_CNk
        _ ≤ 2 ^ c * (2 ^ n) ^ k := Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hN_le k)
        _ = 2 ^ (c + k * n) := by rw [← pow_mul, ← pow_add, Nat.mul_comm]
    have h2 := Nat.clog_mono_right 2 h1
    rwa [Nat.clog_pow 2 (c + k * n) Nat.one_lt_two] at h2
  have hclog_le_log : ∀ m : ℕ, 1 ≤ m →
      ((Nat.clog 2 m : ℕ) : ℝ) + 2 ≤ 5 * Real.log ((m + 2 : ℕ) : ℝ) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
    have hlm_gt1 : 1 < Real.log ((m + 2 : ℕ) : ℝ) :=
      hlog3.trans_le (Real.log_le_log (by norm_num) hm3)
    have hclog_nat : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
    have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ ((m + 2 : ℕ) : ℝ) := by
      have h1 : 2 ^ (Nat.log 2 m) ≤ m + 2 :=
        (Nat.pow_log_le_self 2 (by omega : m ≠ 0)).trans (Nat.le_add_right m 2)
      exact_mod_cast h1
    have hlog_pow := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
    rw [Real.log_pow] at hlog_pow
    have hlog2 := log_two_ge_half'
    have hnatlog : (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m + 2 : ℕ) : ℝ) := by nlinarith
    have hclogR : ((Nat.clog 2 m : ℕ) : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by exact_mod_cast hclog_nat
    linarith
  have hn_log := hclog_le_log N hN1
  have hc_log := hclog_le_log C hC1
  have hsum_le : ((n + t + c + 2 : ℕ) : ℝ) ≤ (25 * ((k : ℝ) + 2)) * L := by
    have hnat : n + t + c + 2 ≤ (k + 1) * n + 2 * c + 2 := by
      rw [Nat.add_one_mul]
      omega
    have hR : ((n + t + c + 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) + 2 * (c : ℝ) + 2 := by
      exact_mod_cast hnat
    have hquad : ((k : ℝ) + 1) * (n : ℝ) + 2 * (c : ℝ) + 2 ≤
        ((k : ℝ) + 2) * ((n : ℝ) + 2) * ((c : ℝ) + 2) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have h1 : 0 ≤ (k : ℝ) * (n : ℝ) * (c : ℝ) := by positivity
      have h2 : 0 ≤ (k : ℝ) * (n : ℝ) := by positivity
      have h3 : 0 ≤ (k : ℝ) * (c : ℝ) := by positivity
      have h4 : 0 ≤ (n : ℝ) * (c : ℝ) := by positivity
      nlinarith
    have hprod : ((n : ℝ) + 2) * ((c : ℝ) + 2) ≤ 25 * L := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) + 2 := by positivity
      have hmul := mul_le_mul hn_log hc_log hc_nn (by linarith)
      dsimp only [L]
      linarith
    have hk2_nn : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    calc
      ((n + t + c + 2 : ℕ) : ℝ)
          ≤ ((k : ℝ) + 2) * (((n : ℝ) + 2) * ((c : ℝ) + 2)) := by linarith
      _ ≤ ((k : ℝ) + 2) * (25 * L) := mul_le_mul_of_nonneg_left hprod hk2_nn
      _ = (25 * ((k : ℝ) + 2)) * L := by ring
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp1_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_posR.le
    linarith
  have hpowTC :
      ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤
        2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) := by
    have h1 : ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (2 * (T : ℝ)) ^ (1 - 1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2t_le hexp1_nn
    have h2 : ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ (2 * (C : ℝ)) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2c_le (by positivity)
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg T),
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg C)] at hprod
    have h2pow : (2 : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ)) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc
      ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ))
          ≤ (2 : ℝ) ^ (1 - 1 / (k : ℝ)) * (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
              ((2 : ℝ) ^ (1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) := hprod
      _ = ((2 : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ))) *
            ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) := by ring
      _ = 2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) := by rw [h2pow]
  have hKconst_le_LB : Kconst ≤ L ^ B := by
    have h1 : Kconst = (Real.log 3 * Real.log 3) ^ B := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log 3 * Real.log 3)]
      dsimp only [B]
      rw [mul_div_cancel₀ _ hlog_base_pos.ne', Real.exp_log (by linarith)]
    rw [h1]
    exact Real.rpow_le_rpow (by linarith) hL_ge hB_nn
  have hLA : ((n + t + c + 2 : ℕ) : ℝ) ^ A ≤ (25 * ((k : ℝ) + 2)) ^ A * L ^ A := by
    have h1 := Real.rpow_le_rpow (by positivity) hsum_le (by linarith : (0 : ℝ) ≤ A)
    rwa [Real.mul_rpow (by positivity) hL_pos.le] at h1
  calc
    (dissatisfaction (playOfProfiles σ S) i : ℝ)
        ≤ (minTupleDissat k N T C hk : ℝ) := hbase_le
    _ ≤ (minTupleDissat k (2 ^ n) (2 ^ t) (2 ^ c) hk : ℝ) := by exact_mod_cast hD_le
    _ ≤ ((2 ^ t : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * ((2 ^ c : ℕ) : ℝ) ^ (1 / (k : ℝ)) *
          ((n + t + c + 2 : ℕ) : ℝ) ^ A := hpow2 n t c
    _ ≤ (2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)))) *
          ((25 * ((k : ℝ) + 2)) ^ A * L ^ A) :=
        mul_le_mul hpowTC hLA (by positivity) (by positivity)
    _ = ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) * (Kconst * L ^ A) := by
        dsimp only [Kconst]; ring
    _ ≤ ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ))) * (L ^ B * L ^ A) := by
        gcongr
    _ = (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ (A + B) := by
        rw [← Real.rpow_add hL_pos, add_comm B A]

/-- Smoothed-logarithm version of **Theorem 1** in `C`-conflict perpetual voting, valid for all
`k ≥ 1` and all `N, T, C : ℕ`. -/
theorem thm_kolmogorov_all {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N T C : ℕ,
      ∃ σ : DMStrategy k N, GuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W) := by
  obtain ⟨W, hWpos, hbound⟩ := thm_kolmogorov_tuple_all hk
  refine ⟨W, hWpos, fun N T C ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N T C
  exact ⟨σ, guaranteesDissatisfaction_of_tuple hσ⟩

/-- Uniform gap above `1` for integer pairs `(N, C)` satisfying `1 < Real.log N * Real.log C`:
every such integer pair satisfies `2 ≤ N`, `2 ≤ C`, and `16 / 15 ≤ Real.log N * Real.log C`
(the minimum occurs at `{N, C} = {2, 5}`). -/
private theorem log_mul_log_ge_of_gt_one {N C : ℕ}
    (h : 1 < Real.log (N : ℝ) * Real.log (C : ℝ)) :
    2 ≤ N ∧ 2 ≤ C ∧ (16 : ℝ) / 15 ≤ Real.log (N : ℝ) * Real.log (C : ℝ) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have h01 : N = 0 ∨ N = 1 := by omega
    rcases h01 with rfl | rfl <;> (simp at h; norm_num at h)
  have hC2 : 2 ≤ C := by
    by_contra hlt
    have h01 : C = 0 ∨ C = 1 := by omega
    rcases h01 with rfl | rfl <;> (simp at h; norm_num at h)
  refine ⟨hN2, hC2, ?_⟩
  have he_lt : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2718 : ℝ) / 1000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by
    have h1 : (Real.exp (2 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
      conv_lhs =>
        rw [← Real.exp_nat_mul, show (3 : ℕ) * ((2 : ℝ) / 3) = (2 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
      have h3 : (Real.exp 1) ^ 2 < ((272 : ℝ) / 100) ^ 2 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      linarith [show ((272 : ℝ) / 100) ^ 2 < (2 : ℝ) ^ 3 by norm_num]
    have h2 : Real.exp (2 / 3) < 2 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 3
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h1 : (2 : ℝ) ^ 10 < (Real.exp (7 / 10)) ^ 10 := by
      conv_rhs =>
        rw [← Real.exp_nat_mul, show (10 : ℕ) * ((7 : ℝ) / 10) = (7 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
      have h3 : ((2718 : ℝ) / 1000) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      linarith [show (2 : ℝ) ^ 10 < ((2718 : ℝ) / 1000) ^ 7 by norm_num]
    have h2 : (2 : ℝ) < Real.exp (7 / 10) := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (Real.exp_pos _).le hge 10
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
  have hlog5_gt : (8 : ℝ) / 5 < Real.log 5 := by
    have h1 : (Real.exp (8 / 5)) ^ 5 < (5 : ℝ) ^ 5 := by
      conv_lhs =>
        rw [← Real.exp_nat_mul, show (5 : ℕ) * ((8 : ℝ) / 5) = (8 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
      have h3 : (Real.exp 1) ^ 8 < ((272 : ℝ) / 100) ^ 8 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      linarith [show ((272 : ℝ) / 100) ^ 8 < (5 : ℝ) ^ 5 by norm_num]
    have h2 : Real.exp (8 / 5) < 5 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hge 5
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hlog3_gt : (13 : ℝ) / 12 < Real.log 3 := by
    have h1 : (Real.exp (13 / 12)) ^ 12 < (3 : ℝ) ^ 12 := by
      conv_lhs =>
        rw [← Real.exp_nat_mul, show (12 : ℕ) * ((13 : ℝ) / 12) = (13 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
      have h3 : (Real.exp 1) ^ 13 < ((272 : ℝ) / 100) ^ 13 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      linarith [show ((272 : ℝ) / 100) ^ 13 < (3 : ℝ) ^ 12 by norm_num]
    have h2 : Real.exp (13 / 12) < 3 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 12
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog24_lt : Real.log 2 * Real.log 4 < 1 := by
    rw [hlog4_eq]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  by_cases hNeq2 : N = 2
  · subst hNeq2
    have hC5 : 5 ≤ C := by
      by_contra hlt
      have hC4 : (C : ℝ) ≤ 4 := by exact_mod_cast (show C ≤ 4 by omega)
      have hle : Real.log (C : ℝ) ≤ Real.log 4 := Real.log_le_log (by positivity) hC4
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : Real.log 2 * Real.log (C : ℝ) ≤ Real.log 2 * Real.log 4 :=
        mul_le_mul_of_nonneg_left hle hlog2_nn
      norm_num at h
      linarith
    have hC5R : (5 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC5
    have hlogC : (8 : ℝ) / 5 ≤ Real.log (C : ℝ) :=
      hlog5_gt.le.trans (Real.log_le_log (by norm_num) hC5R)
    norm_num
    nlinarith
  · by_cases hCeq2 : C = 2
    · subst hCeq2
      have hN5 : 5 ≤ N := by
        by_contra hlt
        have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
        have hle : Real.log (N : ℝ) ≤ Real.log 4 := Real.log_le_log (by positivity) hN4
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have : Real.log (N : ℝ) * Real.log 2 ≤ Real.log 4 * Real.log 2 :=
          mul_le_mul_of_nonneg_right hle hlog2_nn
        norm_num at h
        linarith
      have hN5R : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      have hlogN : (8 : ℝ) / 5 ≤ Real.log (N : ℝ) :=
        hlog5_gt.le.trans (Real.log_le_log (by norm_num) hN5R)
      norm_num
      nlinarith
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      have hC3 : (3 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 3 ≤ C by omega)
      have hlogN : (13 : ℝ) / 12 ≤ Real.log (N : ℝ) :=
        hlog3_gt.le.trans (Real.log_le_log (by norm_num) hN3)
      have hlogC : (13 : ℝ) / 12 ≤ Real.log (C : ℝ) :=
        hlog3_gt.le.trans (Real.log_le_log (by norm_num) hC3)
      nlinarith

/-- For any `W₀ > 0`, there exists `W > 0` such that for all `N, C : ℕ` with
`1 < Real.log N * Real.log C`,
`(Real.log (N + 2) * Real.log (C + 2)) ^ W₀ ≤ (Real.log N * Real.log C) ^ W`. -/
theorem exists_log_add2_rpow_le_log_rpow {W₀ : ℝ} (hW₀pos : 0 < W₀) :
    ∃ W : ℝ, 0 < W ∧ ∀ N C : ℕ, 1 < Real.log (N : ℝ) * Real.log (C : ℝ) →
      (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₀ ≤
        (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W := by
  have h16 : (1 : ℝ) < 16 / 15 := by norm_num
  have hlog16_pos : 0 < Real.log (16 / 15) := Real.log_pos h16
  have h4W_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ W₀ := Real.one_le_rpow (by norm_num) hW₀pos.le
  let B₁ : ℝ := Real.log ((4 : ℝ) ^ W₀) / Real.log (16 / 15)
  have hB₁_nn : 0 ≤ B₁ := div_nonneg (Real.log_nonneg h4W_ge1) hlog16_pos.le
  refine ⟨W₀ + B₁, by linarith, fun N C hlog ↦ ?_⟩
  obtain ⟨hN2, hC2, hgap⟩ := log_mul_log_ge_of_gt_one hlog
  have hlog_add2 : ∀ m : ℕ, 2 ≤ m → Real.log ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    intro m hm
    have hsq : ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
      have hnat : m + 2 ≤ m * m := by nlinarith
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hle := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  have hNlog := hlog_add2 N hN2
  have hClog := hlog_add2 C hC2
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogC_nn : 0 ≤ Real.log (C : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ C by omega))
  have hlogN2_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega))
  have hlogC2_nn : 0 ≤ Real.log ((C + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ C + 2 by omega))
  have hprod_le :
      Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ) ≤
        4 * (Real.log (N : ℝ) * Real.log (C : ℝ)) := by
    have hmul := mul_le_mul hNlog hClog hlogC2_nn (by linarith)
    linarith
  have h1 := Real.rpow_le_rpow (mul_nonneg hlogN2_nn hlogC2_nn) hprod_le hW₀pos.le
  rw [Real.mul_rpow (by norm_num) (mul_nonneg hlogN_nn hlogC_nn)] at h1
  have h4_le : (4 : ℝ) ^ W₀ ≤ (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ B₁ := by
    have heq : (4 : ℝ) ^ W₀ = ((16 : ℝ) / 15) ^ B₁ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
      dsimp only [B₁]
      rw [mul_div_cancel₀ _ hlog16_pos.ne', Real.exp_log (by positivity)]
    rw [heq]
    exact Real.rpow_le_rpow (by norm_num) hgap hB₁_nn
  have hLpos : 0 < Real.log (N : ℝ) * Real.log (C : ℝ) := by linarith
  calc
    (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₀
        ≤ (4 : ℝ) ^ W₀ * (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W₀ := h1
    _ ≤ (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ B₁ *
          (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W₀ := by gcongr
    _ = (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ (W₀ + B₁) := by
          rw [← Real.rpow_add hLpos, add_comm B₁ W₀]

/-- **Theorem 1 (tuple-conflict form)** (`main.tex:284-287`, ):
For every `k ≥ 1`, there exists `W > 0` such that for all `N, T, C` satisfying the sharp domain
condition `1 < Real.log N * Real.log C`, there exists a Decision Maker strategy in tuple
`C`-conflict perpetual voting guaranteeing dissatisfaction at most
`T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W`. -/
theorem thm_kolmogorov_tuple {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N T C : ℕ, 1 < Real.log (N : ℝ) * Real.log (C : ℝ) →
      ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W) := by
  obtain ⟨W₀, hW₀pos, hbound⟩ := thm_kolmogorov_tuple_all hk
  obtain ⟨W, hWpos, hlog_le⟩ := exists_log_add2_rpow_le_log_rpow hW₀pos
  refine ⟨W, hWpos, fun N T C hlog ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N T C
  refine ⟨σ, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff] at hσ ⊢
  intro S hS i
  exact (hσ S hS i).trans (mul_le_mul_of_nonneg_left (hlog_le N C hlog) (by positivity))

/-- **Theorem 1** (`main.tex:284-287`, ):
For every `k ≥ 1`, there exists `W > 0` such that for all `N, T, C` with
`1 < Real.log N * Real.log C`, there exists a Decision Maker strategy in `C`-conflict perpetual
voting with `k` options, `N` agents, and `T` rounds guaranteeing dissatisfaction at most
`T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W`. -/
theorem thm_kolmogorov {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N T C : ℕ, 1 < Real.log (N : ℝ) * Real.log (C : ℝ) →
      ∃ σ : DMStrategy k N, GuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W) := by
  obtain ⟨W, hWpos, hbound⟩ := thm_kolmogorov_tuple hk
  refine ⟨W, hWpos, fun N T C hlog ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N T C hlog
  exact ⟨σ, guaranteesDissatisfaction_of_tuple hσ⟩

end Papers.arxiv_2501_01969
