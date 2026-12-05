module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.CycleNotation
public import TauCeti.GroupTheory.Perm.Basic

/-!
# Canonical Cycle Decompositions and Left-to-Right Maxima Splitting

This module formalizes canonical cycle notation in $B_n$ (existence and uniqueness), the unique
single-cycle representation of $\pi \in \mathfrak{C}_{B, n + 1}^+$ ending in $n + 1$, and cycle
splitting at strict left-to-right maxima from Section 2.1 (`\label{sec:background1}`), Section 3.1
(`\label{sec:algorithm_on_cycles}`), and Section 4.1 (`\label{sec:inverse_algorithm}`) of Kevin Liu,
*Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`).

## Main declarations

- `Papers.«arxiv-2508.02432».singleCycleWithLastMax`: unique single-cycle notation of
  $\pi \in \mathfrak{C}_{B, n + 1}^+$ with $n + 1$ in the final position.
- `Papers.«arxiv-2508.02432».IsCanonicalCycleDecomp`,
  `Papers.«arxiv-2508.02432».canonicalCycleDecomp`,
  `Papers.«arxiv-2508.02432».eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp`: canonical cycle
  notation in $B_n$, existence, evaluation recovery, and uniqueness.
- `Papers.«arxiv-2508.02432».ltrMaximaSplit`, `Papers.«arxiv-2508.02432».concatWithMax`,
  `Papers.«arxiv-2508.02432».ltrMaximaSplit_flatten_of_isCanonicalCycleDecomp`: splitting a word at
  strict left-to-right maxima and round-trip equivalence with canonical cycle notation.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.1 (`\label{sec:background1}`), lines 190–198 (canonical cycle notation & example).
  - Section 3.1 (`\label{sec:algorithm_on_cycles}`), lines 298–300, 319–321.
  - Section 4.1 (`\label{sec:inverse_algorithm}`), lines 853–856, 883–887.
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv

section OrbitsAndSingleCycle

/-- The unique signed value in `σ`'s one-line/cycle notation having absolute value `k + 1`. -/
@[expose] def signedEntry {n : ℕ} (σ : SignedPerm n) (k : Fin n) : ℤ :=
  σ.signedVal (σ.perm⁻¹ k)

@[simp] lemma natAbs_signedEntry {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    (signedEntry σ k).natAbs = k.val + 1 := by
  simp [signedEntry]

@[simp] lemma signedEntry_perm {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    signedEntry σ (σ.perm k) = σ.signedVal k := by
  simp [signedEntry]

theorem signedEntry_injective {n : ℕ} (σ : SignedPerm n) :
    Function.Injective (signedEntry σ) := by
  intro i j hij
  have habs := congrArg Int.natAbs hij
  simp only [natAbs_signedEntry] at habs
  exact Fin.ext (Nat.succ.inj habs)

/-- Computable orbit length of `k : Fin n` under `ω : Equiv.Perm (Fin n)`. -/
@[expose] def orbitLen {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) : ℕ :=
  ((List.range n).find? fun t ↦ decide (((ω ^ (t + 1)) k) = k)).getD 0 + 1

theorem orbitLen_eq_minimalPeriod {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) :
    orbitLen ω k = Function.minimalPeriod ω k := by
  have hper_mem : k ∈ Function.periodicPts (ω : Fin n → Fin n) := by
    obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinOrder_of_finite ω
    refine ⟨m, hm_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    simpa [Equiv.Perm.coe_pow] using congrArg (fun g : Equiv.Perm (Fin n) ↦ g k) hm_eq
  have hmp_pos : 0 < Function.minimalPeriod ω k :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper_mem
  have hmp_le : Function.minimalPeriod ω k ≤ n := by
    rw [← Equiv.Perm.ncard_setOf_sameCycle (σ := ω) k]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  have hmp_eq : (ω ^ Function.minimalPeriod ω k) k = k := by
    simp [Equiv.Perm.coe_pow]
  unfold orbitLen
  cases hfind : (List.range n).find? fun t ↦ decide (((ω ^ (t + 1)) k) = k) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp hfind (Function.minimalPeriod ω k - 1)
      (List.mem_range.mpr (by omega))
    have hpow : (ω ^ (Function.minimalPeriod ω k - 1 + 1)) k = k := by
      have heq : Function.minimalPeriod ω k - 1 + 1 = Function.minimalPeriod ω k := by omega
      rwa [heq]
    simp [hpow] at hall
  | some t =>
    simp only [Option.getD_some]
    have ht_eq : (ω ^ (t + 1)) k = k := by simpa using List.find?_some hfind
    have ht_per : Function.IsPeriodicPt (ω : Fin n → Fin n) (t + 1) k := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      exact ht_eq
    have hle : Function.minimalPeriod ω k ≤ t + 1 := ht_per.minimalPeriod_le (by omega)
    have hge : t + 1 ≤ Function.minimalPeriod ω k := by
      by_contra hlt
      obtain ⟨_, xs, ys, hlist, hpref⟩ := List.find?_eq_some_iff_append.mp hfind
      have hlen_lt : xs.length < n := by
        have h1 := congrArg List.length hlist
        simp only [List.length_range, List.length_append, List.length_cons] at h1
        omega
      have hxs_eq_t : xs.length = t := by
        have hget := congrArg (fun l : List ℕ ↦ l[xs.length]?) hlist
        rw [List.getElem?_range hlen_lt, List.getElem?_append_right le_rfl] at hget
        simpa using hget
      let m0 := Function.minimalPeriod ω k - 1
      have hm0_lt : m0 < xs.length := by omega
      have hm0_n : m0 < n := by omega
      have hget_m0 := congrArg (fun l : List ℕ ↦ l[m0]?) hlist
      rw [List.getElem?_range hm0_n, List.getElem?_append_left hm0_lt,
        List.getElem?_eq_getElem hm0_lt] at hget_m0
      have hm0_mem : m0 ∈ xs := by
        have heq : xs[m0] = m0 := Option.some.inj hget_m0.symm
        exact heq ▸ List.getElem_mem hm0_lt
      have hnot := hpref m0 hm0_mem
      have hm0_pow : (ω ^ (m0 + 1)) k = k := by
        have heq : m0 + 1 = Function.minimalPeriod ω k := by omega
        rwa [heq]
      simp [hm0_pow] at hnot
    omega

theorem orbitLen_pos {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) :
    1 ≤ orbitLen ω k := by
  unfold orbitLen; omega

theorem orbitLen_le {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) :
    orbitLen ω k ≤ n := by
  rw [orbitLen_eq_minimalPeriod, ← Equiv.Perm.ncard_setOf_sameCycle (σ := ω) k]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

theorem pow_orbitLen {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) :
    (ω ^ orbitLen ω k) k = k := by
  rw [orbitLen_eq_minimalPeriod]
  simp [Equiv.Perm.coe_pow]

theorem nodup_orbit_list {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : Fin n) :
    ((List.range (orbitLen ω k)).map fun t ↦ (ω ^ t) k).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.val < orbitLen ω k := by simpa using i.isLt
  have hj : j.val < orbitLen ω k := by simpa using j.isLt
  simp only [List.getElem_map, List.getElem_range] at hij
  by_contra hne
  have horder : ∀ a b : ℕ, a < b → b < orbitLen ω k → (ω ^ a) k = (ω ^ b) k → False := by
    intro a b hab hb heq
    have hdiff_pos : 0 < b - a := by omega
    have hsub : (ω ^ (b - a)) k = k := by
      have hb_eq : b = a + (b - a) := by omega
      rw [hb_eq, pow_add, Equiv.Perm.mul_apply] at heq
      exact (ω ^ a).injective heq.symm
    have hper : Function.IsPeriodicPt (ω : Fin n → Fin n) (b - a) k := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      exact hsub
    have hle := hper.minimalPeriod_le hdiff_pos
    rw [← orbitLen_eq_minimalPeriod] at hle
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact horder i.val j.val hlt hj hij
  · exact horder j.val i.val hgt hi hij.symm

theorem mem_orbit_list_iff_sameCycle {n : ℕ} (ω : Equiv.Perm (Fin n)) (k x : Fin n) :
    x ∈ (List.range (orbitLen ω k)).map (fun t ↦ (ω ^ t) k) ↔ ω.SameCycle k x := by
  classical
  let l := (List.range (orbitLen ω k)).map (fun t ↦ (ω ^ t) k)
  let s : Finset (Fin n) := l.toFinset
  let tset : Finset (Fin n) := Finset.univ.filter (ω.SameCycle k)
  have hsub : s ⊆ tset := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨t, _, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, by simp⟩⟩
  have hcard : s.card = tset.card := by
    rw [List.toFinset_card_of_nodup (nodup_orbit_list ω k), List.length_map, List.length_range,
      orbitLen_eq_minimalPeriod, ← Equiv.Perm.ncard_setOf_sameCycle (σ := ω) k]
    have hcoe : (tset : Set (Fin n)) = {y | ω.SameCycle k y} := by ext y; simp [tset]
    rw [← hcoe, Set.ncard_coe_finset]
  have heq : s = tset := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← List.mem_toFinset]
  change x ∈ s ↔ _
  rw [heq]
  simp [tset]

/-- Cycle list starting at `k : Fin n` in `σ : SignedPerm n`. -/
@[expose] def cycleFrom {n : ℕ} (σ : SignedPerm n) (k : Fin n) : List ℤ :=
  (List.range (orbitLen σ.perm k)).map fun t ↦ signedEntry σ ((σ.perm ^ t) k)

theorem cycleFrom_ne_nil {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    cycleFrom σ k ≠ [] := by
  have hne : orbitLen σ.perm k ≠ 0 := Nat.pos_iff_ne_zero.mp (orbitLen_pos σ.perm k)
  simp [cycleFrom, hne]

theorem getD_zero_cycleFrom {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    (cycleFrom σ k).getD 0 0 = signedEntry σ k := by
  have hpos : 0 < orbitLen σ.perm k := orbitLen_pos σ.perm k
  simp [cycleFrom, List.getD_eq_getElem?_getD, hpos]

theorem mem_cycleFrom_iff {n : ℕ} (σ : SignedPerm n) (k : Fin n) (z : ℤ) :
    z ∈ cycleFrom σ k ↔ ∃ x : Fin n, σ.perm.SameCycle k x ∧ signedEntry σ x = z := by
  unfold cycleFrom
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(σ.perm ^ t) k, ?_, rfl⟩
    exact (mem_orbit_list_iff_sameCycle σ.perm k _).mp (List.mem_map_of_mem ht)
  · rintro ⟨x, hsc, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((mem_orbit_list_iff_sameCycle σ.perm k x).mpr hsc)
    exact ⟨t, ht, rfl⟩

/-- Unique single-cycle notation of $\pi \in \mathfrak{C}_{B, n + 1}^+$ with $n + 1$ in the final
position (`main.tex:319`). -/
@[expose] def singleCycleWithLastMax {n : ℕ} (π : SignedPerm (n + 1)) : List ℤ :=
  cycleFrom π (π.perm (Fin.last n))

theorem orbitLen_of_isCyclicPerm {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : IsCyclicPerm ω)
    (k : Fin (n + 1)) : orbitLen ω k = n + 1 := by
  rw [orbitLen_eq_minimalPeriod]
  have hsc := (isCyclicPerm_iff_forall_sameCycle (Nat.succ_pos n) ω).mp hω k
  simpa using Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle ω hsc k

theorem isCycleDecomp_singleCycleWithLastMax {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    IsCycleDecomp (n + 1) [singleCycleWithLastMax π] := by
  have hcyc : IsCyclicPerm π.perm :=
    (isCyclicSignedPerm_iff π).mp ((mem_cyclicSignedPermsPos_iff π).mp hπ).1
  have hlen_orb : orbitLen π.perm (π.perm (Fin.last n)) = n + 1 :=
    orbitLen_of_isCyclicPerm hcyc _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact cycleFrom_ne_nil π _
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, singleCycleWithLastMax,
      cycleFrom, List.map_map]
    have heq : List.map (Int.natAbs ∘ fun t ↦ signedEntry π ((π.perm ^ t) (π.perm (Fin.last n))))
        (List.range (orbitLen π.perm (π.perm (Fin.last n)))) =
        ((List.range (orbitLen π.perm (π.perm (Fin.last n)))).map
          (fun t ↦ (π.perm ^ t) (π.perm (Fin.last n)))).map
          (fun x : Fin (n + 1) ↦ x.val + 1) := by
      rw [List.map_map]
      congr 1
      funext t
      exact natAbs_signedEntry π _
    rw [heq]
    exact (nodup_orbit_list π.perm _).map fun a b hab ↦ Fin.ext (Nat.succ.inj hab)
  · simp [singleCycleWithLastMax, cycleFrom, hlen_orb]
  · intro z hz
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hz
    obtain ⟨x, _, rfl⟩ := (mem_cycleFrom_iff π _ z).mp hz
    simp only [natAbs_signedEntry]
    exact ⟨by omega, by omega⟩

theorem cycleDecompToSignedPerm_singleCycleWithLastMax {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    cycleDecompToSignedPerm (n + 1) [singleCycleWithLastMax π] = π := by
  have hcd := isCycleDecomp_singleCycleWithLastMax hπ
  have hcyc : IsCyclicPerm π.perm :=
    (isCyclicSignedPerm_iff π).mp ((mem_cyclicSignedPermsPos_iff π).mp hπ).1
  refine SignedPerm.eq_of_forall_signedVal fun i ↦ ?_
  rw [signedVal_cycleDecompToSignedPerm hcd]
  have hsc : π.perm.SameCycle (π.perm (Fin.last n)) i :=
    (isCyclicPerm_iff_forall_sameCycle (Nat.succ_pos n) π.perm).mp hcyc _ i
  obtain ⟨t, ht, hti⟩ := List.mem_map.mp
    ((mem_orbit_list_iff_sameCycle π.perm _ i).mpr hsc)
  rw [List.mem_range] at ht
  have hp : (0, t) ∈ allPositions [singleCycleWithLastMax π] := by
    simp [singleCycleWithLastMax, cycleFrom, ht]
  have hent : entryAt [singleCycleWithLastMax π] (0, t) = signedEntry π i := by
    simp [entryAt, singleCycleWithLastMax, cycleFrom, List.getD_eq_getElem?_getD, ht, hti]
  have habs_ent : (entryAt [singleCycleWithLastMax π] (0, t)).natAbs = i.val + 1 := by
    rw [hent, natAbs_signedEntry]
  rw [← habs_ent, cycleNextVal_entryAt hcd hp]
  simp only [nextAtPos, List.getD_cons_zero]
  by_cases hlt : t + 1 < orbitLen π.perm (π.perm (Fin.last n))
  · simp only [singleCycleWithLastMax, cycleFrom, List.getD_eq_getElem?_getD, List.length_map,
      List.length_range, hlt, List.getElem?_eq_getElem, Option.getD_some, List.getElem_map,
      List.getElem_range]
    rw [pow_succ', Equiv.Perm.mul_apply, hti, signedEntry_perm]
  · have heq : t + 1 = orbitLen π.perm (π.perm (Fin.last n)) := by omega
    have hnot : ¬ t + 1 < (singleCycleWithLastMax π).length := by
      simp [singleCycleWithLastMax, cycleFrom]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hnot),
      Option.getD_none, singleCycleWithLastMax, getD_zero_cycleFrom]
    have hpow_end : π.perm i = π.perm (Fin.last n) := by
      rw [← hti, ← Equiv.Perm.mul_apply, ← pow_succ', heq, pow_orbitLen]
    rw [← hpow_end, signedEntry_perm]

theorem singleCycleWithLastMax_eq_dropLast_append {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    singleCycleWithLastMax π = (singleCycleWithLastMax π).dropLast ++ [(n + 1 : ℤ)] := by
  obtain ⟨hcyc_s, hpos⟩ := (mem_cyclicSignedPermsPos_iff π).mp hπ
  have hcyc : IsCyclicPerm π.perm := (isCyclicSignedPerm_iff π).mp hcyc_s
  have hlen_orb : orbitLen π.perm (π.perm (Fin.last n)) = n + 1 :=
    orbitLen_of_isCyclicPerm hcyc _
  have hne : singleCycleWithLastMax π ≠ [] := cycleFrom_ne_nil π _
  have hlen_pos : 0 < (singleCycleWithLastMax π).length := List.length_pos_iff.mpr hne
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  congr 1
  rw [List.getLast_eq_getElem hne]
  have hpow_n : (π.perm ^ n) (π.perm (Fin.last n)) = Fin.last n := by
    have h1 : (π.perm ^ (n + 1)) (Fin.last n) = Fin.last n := by
      have h := pow_orbitLen π.perm (Fin.last n)
      rwa [orbitLen_of_isCyclicPerm hcyc (Fin.last n)] at h
    simpa [pow_succ, Equiv.Perm.mul_apply] using h1
  have hget : (singleCycleWithLastMax π)[(singleCycleWithLastMax π).length - 1]'(by omega) =
      signedEntry π ((π.perm ^ n) (π.perm (Fin.last n))) := by
    simp [singleCycleWithLastMax, cycleFrom, hlen_orb]
  rw [hget, hpow_n, signedEntry, SignedPerm.signedVal_def]
  rw [SignedPerm.isNegative_iff] at hpos
  rw [ite_eq_right hpos]
  simp

end OrbitsAndSingleCycle

section CanonicalDecomp

/-- Whether `k : Fin n` attains the maximum signed entry in its `σ.perm`-cycle. -/
@[expose] def isCycleMaxHead {n : ℕ} (σ : SignedPerm n) (k : Fin n) : Bool :=
  (cycleFrom σ k).all fun z ↦ decide (z ≤ signedEntry σ k)

theorem isCycleMaxHead_eq_true_iff {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    isCycleMaxHead σ k = true ↔
      ∀ x : Fin n, σ.perm.SameCycle k x → signedEntry σ x ≤ signedEntry σ k := by
  simp only [isCycleMaxHead, List.all_eq_true, decide_eq_true_eq, mem_cycleFrom_iff]
  exact ⟨fun h x hsc ↦ h (signedEntry σ x) ⟨x, hsc, rfl⟩,
    fun h z ⟨x, hsc, hzx⟩ ↦ hzx ▸ h x hsc⟩

theorem existsUnique_isCycleMaxHead_of_sameCycle {n : ℕ} (σ : SignedPerm n) (x : Fin n) :
    ∃! h : Fin n, σ.perm.SameCycle x h ∧ isCycleMaxHead σ h = true := by
  classical
  let orb : Finset (Fin n) := Finset.univ.filter (σ.perm.SameCycle x)
  have horb_ne : orb.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  obtain ⟨h, hh_mem, hh_max⟩ := orb.exists_max_image (signedEntry σ) horb_ne
  have hsc_xh : σ.perm.SameCycle x h := (Finset.mem_filter.mp hh_mem).2
  refine ⟨h, ⟨hsc_xh, (isCycleMaxHead_eq_true_iff σ h).mpr fun y hsc_hy ↦
    hh_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_xh.trans hsc_hy⟩)⟩, ?_⟩
  rintro h' ⟨hsc_xh', hmax'⟩
  have hle1 : signedEntry σ h' ≤ signedEntry σ h :=
    hh_max h' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_xh'⟩)
  have hle2 : signedEntry σ h ≤ signedEntry σ h' :=
    (isCycleMaxHead_eq_true_iff σ h').mp hmax' h (hsc_xh'.symm.trans hsc_xh)
  exact signedEntry_injective σ (le_antisymm hle2 hle1).symm

/-- Canonical cycle notation $\sigma_1 \sigma_2 \dots \sigma_m$ (`main.tex:190-194`): `cs` is a
valid cycle decomposition in which the first entry of each cycle is strictly larger than all other
entries in that cycle, and the first entries of the cycles are strictly increasing from left to
right. -/
@[expose] def IsCanonicalCycleDecomp (n : ℕ) (cs : List (List ℤ)) : Prop :=
  IsCycleDecomp n cs ∧
    (∀ c ∈ cs, ∀ z ∈ c.tail, z < c.getD 0 0) ∧
    (cs.map fun c ↦ c.getD 0 0).Pairwise (· < ·)

instance instDecidableIsCanonicalCycleDecomp (n : ℕ) (cs : List (List ℤ)) :
    Decidable (IsCanonicalCycleDecomp n cs) :=
  inferInstanceAs (Decidable (IsCycleDecomp n cs ∧
    (∀ c ∈ cs, ∀ z ∈ c.tail, z < c.getD 0 0) ∧
    (cs.map fun c ↦ c.getD 0 0).Pairwise (· < ·)))

/-- Computable canonical cycle decomposition of `σ : SignedPerm n`. -/
@[expose] def canonicalCycleDecomp {n : ℕ} (σ : SignedPerm n) : List (List ℤ) :=
  let heads := ((List.finRange n).filter (isCycleMaxHead σ)).mergeSort
    (fun a b ↦ decide (signedEntry σ a ≤ signedEntry σ b))
  heads.map (cycleFrom σ)

private lemma flatMap_orbit_perm_finRange {n : ℕ} (σ : SignedPerm n)
    (heads : List (Fin n)) (hheads_nodup : heads.Nodup)
    (hheads_mem : ∀ h : Fin n, h ∈ heads ↔ isCycleMaxHead σ h = true) :
    (heads.flatMap fun h ↦
      (List.range (orbitLen σ.perm h)).map fun t ↦ (σ.perm ^ t) h).Perm (List.finRange n) := by
  have hdisj : heads.Pairwise (fun h₁ h₂ ↦ ¬ σ.perm.SameCycle h₁ h₂) := by
    refine hheads_nodup.pairwise_of_forall_ne fun h₁ hh₁ h₂ hh₂ hne hsc ↦ hne ?_
    obtain ⟨u, _, hu_uniq⟩ := existsUnique_isCycleMaxHead_of_sameCycle σ h₁
    exact (hu_uniq h₁ ⟨.rfl, (hheads_mem h₁).mp hh₁⟩).trans
      (hu_uniq h₂ ⟨hsc, (hheads_mem h₂).mp hh₂⟩).symm
  have hnd : (heads.flatMap fun h ↦
      (List.range (orbitLen σ.perm h)).map fun t ↦ (σ.perm ^ t) h).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun h _ ↦ nodup_orbit_list σ.perm h, ?_⟩
    refine hdisj.imp fun {h₁ h₂} hnot ↦ ?_
    dsimp [Function.onFun]
    rw [List.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_orbit_list_iff_sameCycle] at hx₁ hx₂
    exact hnot (hx₁.trans hx₂.symm)
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [List.mem_finRange, iff_true, List.mem_flatMap]
  obtain ⟨h, ⟨hsc, hmax⟩, _⟩ := existsUnique_isCycleMaxHead_of_sameCycle σ x
  exact ⟨h, (hheads_mem h).mpr hmax, (mem_orbit_list_iff_sameCycle σ.perm h x).mpr hsc.symm⟩

theorem isCanonicalCycleDecomp_canonicalCycleDecomp {n : ℕ} (σ : SignedPerm n) :
    IsCanonicalCycleDecomp n (canonicalCycleDecomp σ) := by
  let leB : Fin n → Fin n → Bool := fun a b ↦ decide (signedEntry σ a ≤ signedEntry σ b)
  let heads := ((List.finRange n).filter (isCycleMaxHead σ)).mergeSort leB
  have hheads_perm : heads.Perm ((List.finRange n).filter (isCycleMaxHead σ)) :=
    List.mergeSort_perm _ leB
  have hheads_nodup : heads.Nodup :=
    hheads_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hheads_mem : ∀ h : Fin n, h ∈ heads ↔ isCycleMaxHead σ h = true := by
    intro h
    rw [hheads_perm.mem_iff, List.mem_filter]
    simp
  have horb_perm := flatMap_orbit_perm_finRange σ heads hheads_nodup hheads_mem
  have hflat_eq : (canonicalCycleDecomp σ).flatten =
      (heads.flatMap fun h ↦
        (List.range (orbitLen σ.perm h)).map fun t ↦ (σ.perm ^ t) h).map (signedEntry σ) := by
    change (heads.map (cycleFrom σ)).flatten = _
    clear hheads_perm hheads_nodup hheads_mem horb_perm
    induction heads with
    | nil => rfl
    | cons h hs ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append, ih,
        cycleFrom, List.map_map]
      rfl
  have hcd : IsCycleDecomp n (canonicalCycleDecomp σ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      change c ∈ heads.map (cycleFrom σ) at hc
      rw [List.mem_map] at hc
      obtain ⟨h, _, rfl⟩ := hc
      exact cycleFrom_ne_nil σ h
    · rw [hflat_eq, List.map_map]
      have habs_map : List.map (Int.natAbs ∘ signedEntry σ)
          (heads.flatMap fun h ↦ (List.range (orbitLen σ.perm h)).map fun t ↦ (σ.perm ^ t) h) =
          (heads.flatMap fun h ↦
            (List.range (orbitLen σ.perm h)).map fun t ↦ (σ.perm ^ t) h).map
            (fun x : Fin n ↦ x.val + 1) := by
        congr 1; funext x; exact natAbs_signedEntry σ x
      rw [habs_map]
      exact (horb_perm.nodup_iff.mpr (List.nodup_finRange n)).map
        fun a b hab ↦ Fin.ext (Nat.succ.inj hab)
    · rw [hflat_eq, List.length_map, horb_perm.length_eq, List.length_finRange]
    · intro z hz
      rw [hflat_eq, List.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz
      simp only [natAbs_signedEntry]
      exact ⟨by omega, by omega⟩
  refine ⟨hcd, ?_, ?_⟩
  · intro c hc z hz
    change c ∈ heads.map (cycleFrom σ) at hc
    rw [List.mem_map] at hc
    obtain ⟨h, hh, rfl⟩ := hc
    have hmax := (isCycleMaxHead_eq_true_iff σ h).mp ((hheads_mem h).mp hh)
    rw [getD_zero_cycleFrom]
    have hz_mem : z ∈ cycleFrom σ h := List.mem_of_mem_tail hz
    obtain ⟨x, hsc, rfl⟩ := (mem_cycleFrom_iff σ h z).mp hz_mem
    have hle := hmax x hsc
    have hne : signedEntry σ x ≠ signedEntry σ h := by
      intro heq
      have hnd_cyc : (cycleFrom σ h).Nodup := by
        change ((List.range (orbitLen σ.perm h)).map
          (signedEntry σ ∘ fun t ↦ (σ.perm ^ t) h)).Nodup
        rw [← List.map_map]
        exact (nodup_orbit_list σ.perm h).map (signedEntry_injective σ)
      have hcons : cycleFrom σ h = signedEntry σ h :: (cycleFrom σ h).tail := by
        have h1 := List.cons_head_tail (cycleFrom_ne_nil σ h)
        have hhead : (cycleFrom σ h).head (cycleFrom_ne_nil σ h) = signedEntry σ h := by
          simp [cycleFrom, List.head_map, List.range_eq_range']
        exact h1.symm.trans (congrArg (· :: (cycleFrom σ h).tail) hhead)
      rw [hcons, List.nodup_cons] at hnd_cyc
      exact hnd_cyc.1 (heq ▸ hz)
    omega
  · have hmap_heads : (canonicalCycleDecomp σ).map (fun c ↦ c.getD 0 0) =
        heads.map (signedEntry σ) := by
      change ((heads.map (cycleFrom σ)).map fun c ↦ c.getD 0 0) = _
      rw [List.map_map]
      congr 1
      funext h
      exact getD_zero_cycleFrom σ h
    rw [hmap_heads, List.pairwise_map]
    have hpw_le : heads.Pairwise (fun a b ↦ leB a b = true) :=
      List.pairwise_mergeSort (le := leB)
        (fun a b c hab hbc ↦ by
          dsimp [leB] at hab hbc ⊢; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b ↦ by dsimp [leB]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    refine (hpw_le.and hheads_nodup).imp fun {a b} ⟨hle, hne⟩ ↦ ?_
    dsimp [leB] at hle
    simp only [decide_eq_true_eq] at hle
    have hne' : signedEntry σ a ≠ signedEntry σ b := fun h ↦ hne (signedEntry_injective σ h)
    omega

theorem cycleDecompToSignedPerm_canonicalCycleDecomp {n : ℕ} (σ : SignedPerm n) :
    cycleDecompToSignedPerm n (canonicalCycleDecomp σ) = σ := by
  have hcan := isCanonicalCycleDecomp_canonicalCycleDecomp σ
  let leB : Fin n → Fin n → Bool := fun a b ↦ decide (signedEntry σ a ≤ signedEntry σ b)
  let heads := ((List.finRange n).filter (isCycleMaxHead σ)).mergeSort leB
  have hheads_perm : heads.Perm ((List.finRange n).filter (isCycleMaxHead σ)) :=
    List.mergeSort_perm _ leB
  have hheads_mem : ∀ h : Fin n, h ∈ heads ↔ isCycleMaxHead σ h = true := by
    intro h; rw [hheads_perm.mem_iff, List.mem_filter]; simp
  refine SignedPerm.eq_of_forall_signedVal fun i ↦ ?_
  rw [signedVal_cycleDecompToSignedPerm hcan.1]
  obtain ⟨h, ⟨hsc, hmax⟩, _⟩ := existsUnique_isCycleMaxHead_of_sameCycle σ i
  have hh_mem : h ∈ heads := (hheads_mem h).mpr hmax
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hh_mem
  obtain ⟨t, ht_mem, hti⟩ := List.mem_map.mp
    ((mem_orbit_list_iff_sameCycle σ.perm h i).mpr hsc.symm)
  rw [List.mem_range] at ht_mem
  have hcs_eq : canonicalCycleDecomp σ = heads.map (cycleFrom σ) := rfl
  have hp : (j, t) ∈ allPositions (canonicalCycleDecomp σ) := by
    rw [mem_allPositions_iff, hcs_eq]
    simp [List.getD_eq_getElem?_getD, hj_lt, hj_eq, cycleFrom, ht_mem]
  have hent : entryAt (canonicalCycleDecomp σ) (j, t) = signedEntry σ i := by
    simp [entryAt, hcs_eq, List.getD_eq_getElem?_getD, hj_lt, hj_eq, cycleFrom, ht_mem, hti]
  have habs_ent : (entryAt (canonicalCycleDecomp σ) (j, t)).natAbs = i.val + 1 := by
    rw [hent, natAbs_signedEntry]
  rw [← habs_ent, cycleNextVal_entryAt hcan.1 hp]
  simp only [nextAtPos, hcs_eq, List.getD_eq_getElem?_getD, List.length_map, hj_lt,
    List.getElem?_eq_getElem, Option.getD_some, List.getElem_map, hj_eq]
  by_cases hlt : t + 1 < orbitLen σ.perm h
  · simp only [cycleFrom, List.length_map, List.length_range, hlt, List.getElem?_eq_getElem,
      Option.getD_some, List.getElem_map, List.getElem_range]
    rw [pow_succ', Equiv.Perm.mul_apply, hti, signedEntry_perm]
  · have heq : t + 1 = orbitLen σ.perm h := by omega
    have hnot : ¬ t + 1 < (cycleFrom σ h).length := by simp [cycleFrom]; omega
    have hpos : 0 < (cycleFrom σ h).length := by
      rw [cycleFrom, List.length_map, List.length_range]
      exact orbitLen_pos σ.perm h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot), Option.getD_none,
      List.getElem?_eq_getElem hpos, Option.getD_some]
    simp only [cycleFrom, List.getElem_map, List.getElem_range, pow_zero, Equiv.Perm.one_apply]
    have hpow_end : σ.perm i = h := by
      rw [← hti, ← Equiv.Perm.mul_apply, ← pow_succ', heq, pow_orbitLen]
    rw [← hpow_end, signedEntry_perm]

/-- Uniqueness of canonical cycle notation: any canonical cycle decomposition representing `σ`
equals `canonicalCycleDecomp σ`. -/
theorem eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp {n : ℕ} {cs : List (List ℤ)}
    {σ : SignedPerm n} (hcan : IsCanonicalCycleDecomp n cs)
    (hσ : cycleDecompToSignedPerm n cs = σ) :
    cs = canonicalCycleDecomp σ := by
  subst hσ
  let σ := cycleDecompToSignedPerm n cs
  rcases eq_or_ne n 0 with rfl | hn0
  · have hflat : cs.flatten = [] := List.length_eq_zero_iff.mp hcan.1.2.2.1
    have hcs_nil : cs = [] := by
      cases cs with
      | nil => rfl
      | cons c cs' =>
        exfalso
        rw [List.flatten_cons, List.append_eq_nil_iff] at hflat
        exact hcan.1.1 c List.mem_cons_self hflat.1
    rw [hcs_nil]
    simp [canonicalCycleDecomp]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hcyc_eq : ∀ (j : ℕ) (hj : j < cs.length),
      ∃ kj : Fin n, cs[j] = cycleFrom σ kj ∧ isCycleMaxHead σ kj = true := by
    intro j hj
    let c := cs[j]
    have hc_ne : c ≠ [] := hcan.1.1 c (List.getElem_mem hj)
    have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc_ne
    have h0_mem : c[0] ∈ cs.flatten := List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩
    have h0_bd := hcan.1.2.2.2 c[0] h0_mem
    let kj : Fin n := ⟨c[0].natAbs - 1, by omega⟩
    have hstep_entry : ∀ r : ℕ, (hr : r < c.length) →
        let kr : Fin n := ⟨(c[r]'hr).natAbs - 1, by
          have := hcan.1.2.2.2 c[r] (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
          omega⟩
        c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos) = signedEntry σ (σ.perm kr) ∧
          σ.perm kr = ⟨(c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos)).natAbs - 1, by
            have := hcan.1.2.2.2 (c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos))
              (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
            omega⟩ := by
      intro r hr kr
      have hp : (j, r) ∈ allPositions cs := by
        simp [List.getD_eq_getElem?_getD, hj, c, hr]
      have hent : entryAt cs (j, r) = c[r] := by
        simp [entryAt, List.getD_eq_getElem?_getD, hj, c, hr]
      have hkr_val : kr.val + 1 = (entryAt cs (j, r)).natAbs := by
        rw [hent]
        have := hcan.1.2.2.2 c[r] (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
        dsimp [kr]; omega
      have hval : σ.signedVal kr = nextAtPos cs (j, r) := by
        rw [signedVal_cycleDecompToSignedPerm hcan.1, hkr_val, cycleNextVal_entryAt hcan.1 hp]
      have hnext : nextAtPos cs (j, r) = c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos) := by
        simp only [nextAtPos, List.getD_eq_getElem?_getD, hj, List.getElem?_eq_getElem,
          Option.getD_some]
        change c.getD (r + 1) (c.getD 0 0) = c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos)
        by_cases hlt : r + 1 < c.length
        · have hmod : (r + 1) % c.length = r + 1 := Nat.mod_eq_of_lt hlt
          simp [List.getD_eq_getElem?_getD, hlt, hmod]
        · have heq : r + 1 = c.length := by omega
          simp [List.getD_eq_getElem?_getD, hc_pos, heq]
      rw [hnext] at hval
      refine ⟨by rw [signedEntry_perm, hval], ?_⟩
      have habs := congrArg Int.natAbs hval
      rw [SignedPerm.natAbs_signedVal] at habs
      let mnext := (c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos)).natAbs
      change (σ.perm kr).val + 1 = mnext at habs
      have hm_pos : 1 ≤ mnext :=
        (hcan.1.2.2.2 (c[(r + 1) % c.length]'(Nat.mod_lt _ hc_pos))
          (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)).1
      refine Fin.ext ?_
      change (σ.perm kr).val = mnext - 1
      omega
    have hpow_idx : ∀ r : ℕ, (hr : r ≤ c.length) →
        (σ.perm ^ r) kj = ⟨(c[r % c.length]'(Nat.mod_lt _ hc_pos)).natAbs - 1, by
          have := hcan.1.2.2.2 (c[r % c.length]'(Nat.mod_lt _ hc_pos))
            (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
          omega⟩ := by
      intro r hr
      induction r with
      | zero => simp [kj]
      | succ r ih =>
        have hr_lt : r < c.length := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hrmod : r % c.length = r := Nat.mod_eq_of_lt hr_lt
        have hidx_eq : (⟨(c[r % c.length]'(Nat.mod_lt _ hc_pos)).natAbs - 1, by
            have := hcan.1.2.2.2 (c[r % c.length]'(Nat.mod_lt _ hc_pos))
              (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
            omega⟩ : Fin n) = ⟨(c[r]'hr_lt).natAbs - 1, by
            have := hcan.1.2.2.2 c[r] (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
            omega⟩ := by
          ext; simp [hrmod]
        rw [hidx_eq, (hstep_entry r hr_lt).2]
    have hval_at : ∀ r : ℕ, (hr : r < c.length) →
        c[r] = signedEntry σ ((σ.perm ^ r) kj) := by
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · have hlast := (hstep_entry (c.length - 1) (by omega)).1
        have hlen_mod : (c.length - 1 + 1) % c.length = 0 := by
          have heq : c.length - 1 + 1 = c.length := by omega
          rw [heq, Nat.mod_self]
        have hklast : σ.perm ⟨(c[c.length - 1]'(by omega)).natAbs - 1, by
            have := hcan.1.2.2.2 (c[c.length - 1]'(by omega))
              (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
            omega⟩ = kj := by
          rw [(hstep_entry (c.length - 1) (by omega)).2]
          ext; simp [hlen_mod, kj]
        simpa [hlen_mod, hklast] using hlast
      · have hprev := (hstep_entry (r - 1) (by omega)).1
        have hrmod : (r - 1 + 1) % c.length = r := by
          have heq : r - 1 + 1 = r := by omega
          rw [heq, Nat.mod_eq_of_lt hr]
        have hkprev : σ.perm ⟨(c[r - 1]'(by omega)).natAbs - 1, by
            have := hcan.1.2.2.2 (c[r - 1]'(by omega))
              (List.mem_flatten.mpr ⟨c, List.getElem_mem hj, by simp⟩)
            omega⟩ = (σ.perm ^ r) kj := by
          have h1 := hpow_idx r hr.le
          have h2 : r % c.length = r := Nat.mod_eq_of_lt hr
          have h3 := (hstep_entry (r - 1) (by omega)).2
          rw [h3]
          ext
          simp [hrmod, h1, h2]
        simpa [hrmod, hkprev] using hprev
    have hper_c : (σ.perm ^ c.length) kj = kj := by
      simpa [kj] using hpow_idx c.length le_rfl
    have horb_le : orbitLen σ.perm kj ≤ c.length := by
      rw [orbitLen_eq_minimalPeriod]
      have hper : Function.IsPeriodicPt (σ.perm : Fin n → Fin n) c.length kj := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
        exact hper_c
      exact hper.minimalPeriod_le hc_pos
    have hc_le : c.length ≤ orbitLen σ.perm kj := by
      by_contra hgt
      have hob_lt : orbitLen σ.perm kj < c.length := by omega
      have hnd_c : (c.map Int.natAbs).Nodup :=
        hcan.1.2.1.sublist ((List.sublist_flatten_of_mem (List.getElem_mem hj)).map Int.natAbs)
      rw [List.nodup_iff_injective_getElem] at hnd_c
      let idx0 : Fin (c.map Int.natAbs).length := ⟨0, by simp [hc_pos]⟩
      let idx1 : Fin (c.map Int.natAbs).length := ⟨orbitLen σ.perm kj, by simp [hob_lt]⟩
      have heq_abs : (c.map Int.natAbs)[idx0.val] = (c.map Int.natAbs)[idx1.val] := by
        simp only [idx0, idx1, List.getElem_map]
        rw [hval_at 0 hc_pos, hval_at (orbitLen σ.perm kj) hob_lt, pow_orbitLen, pow_zero,
          Equiv.Perm.one_apply]
      have hidx := Fin.val_eq_of_eq (@hnd_c idx0 idx1 heq_abs)
      dsimp [idx0, idx1] at hidx
      have := orbitLen_pos σ.perm kj
      omega
    have hlen_eq : c.length = orbitLen σ.perm kj := le_antisymm hc_le horb_le
    have hc_eq : c = cycleFrom σ kj := by
      apply List.ext_getElem
      · simp [cycleFrom, hlen_eq]
      · intro r hr1 hr2
        simp only [cycleFrom, List.getElem_map, List.getElem_range]
        exact hval_at r hr1
    refine ⟨kj, hc_eq, ?_⟩
    rw [isCycleMaxHead_eq_true_iff]
    intro x hsc
    have hmem_z : signedEntry σ x ∈ c := by
      rw [hc_eq, mem_cycleFrom_iff]
      exact ⟨x, hsc, rfl⟩
    have hc_cons : c = c[0] :: c.tail := by
      rw [← List.head_eq_getElem hc_ne, List.cons_head_tail hc_ne]
    rw [hc_cons, List.mem_cons] at hmem_z
    have hc0 : c[0] = signedEntry σ kj := by simpa using hval_at 0 hc_pos
    rcases hmem_z with hhead | htail
    · rw [← hc0, hhead]
    · have hlt := hcan.2.1 c (List.getElem_mem hj) (signedEntry σ x) htail
      have hget0 : c.getD 0 0 = signedEntry σ kj := by
        simp [List.getD_eq_getElem?_getD, hc_pos, hc0]
      omega
  let klist : List (Fin n) :=
    (List.range cs.length).attach.map fun ⟨j, hj⟩ ↦
      (hcyc_eq j (List.mem_range.mp hj)).choose
  have hcs_map : cs = klist.map (cycleFrom σ) := by
    apply List.ext_getElem
    · simp [klist]
    · intro j hj1 hj2
      simp only [klist, List.getElem_map, List.getElem_attach, List.getElem_range]
      exact (hcyc_eq j hj1).choose_spec.1
  let leB : Fin n → Fin n → Bool := fun a b ↦ decide (signedEntry σ a ≤ signedEntry σ b)
  let heads := ((List.finRange n).filter (isCycleMaxHead σ)).mergeSort leB
  have hheads_perm : heads.Perm ((List.finRange n).filter (isCycleMaxHead σ)) :=
    List.mergeSort_perm _ leB
  have hheads_nodup : heads.Nodup :=
    hheads_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hheads_mem : ∀ h : Fin n, h ∈ heads ↔ isCycleMaxHead σ h = true := by
    intro h; rw [hheads_perm.mem_iff, List.mem_filter]; simp
  have hklist_nodup : klist.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    change klist[a.val] = klist[b.val] at hab
    have hp_cs := hcan.2.2
    rw [hcs_map, List.map_map] at hp_cs
    have hmap_eq : List.map ((fun c ↦ c.getD 0 0) ∘ cycleFrom σ) klist =
        klist.map (signedEntry σ) := by
      congr 1; funext k; exact getD_zero_cycleFrom σ k
    rw [hmap_eq, List.pairwise_map] at hp_cs
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt' := List.pairwise_iff_getElem.mp hp_cs a.val b.val a.isLt b.isLt hlt
      rw [hab] at hlt'
      exact lt_irrefl _ hlt'
    · have hlt' := List.pairwise_iff_getElem.mp hp_cs b.val a.val b.isLt a.isLt hgt
      rw [hab] at hlt'
      exact lt_irrefl _ hlt'
  have hklist_perm : klist.Perm heads := by
    refine (List.perm_ext_iff_of_nodup hklist_nodup hheads_nodup).mpr fun h ↦ ⟨?_, ?_⟩
    · intro hh
      simp only [klist, List.mem_map, List.mem_attach, true_and] at hh
      obtain ⟨⟨j, hj⟩, rfl⟩ := hh
      exact (hheads_mem _).mpr (hcyc_eq j (List.mem_range.mp hj)).choose_spec.2
    · intro hh
      have hmax := (hheads_mem h).mp hh
      obtain ⟨p, hp, hph⟩ := exists_mem_allPositions_of_mem_Icc hcan.1
        (by omega : 1 ≤ h.val + 1) (by omega : h.val + 1 ≤ n)
      have hp1 : p.1 < cs.length := (mem_allPositions_iff cs p).mp hp |>.1
      have hp2 : p.2 < (cs[p.1]'hp1).length := by
        have := (mem_allPositions_iff cs p).mp hp |>.2
        simpa [List.getD_eq_getElem?_getD, hp1] using this
      let kj := (hcyc_eq p.1 hp1).choose
      have hspec := (hcyc_eq p.1 hp1).choose_spec
      have hent_mem : entryAt cs p ∈ cycleFrom σ kj := by
        rw [← hspec.1]
        have hent_eq : entryAt cs p = (cs[p.1]'hp1)[p.2]'hp2 := by
          simp [entryAt, List.getD_eq_getElem?_getD, hp1, hp2]
        rw [hent_eq]
        exact List.getElem_mem hp2
      obtain ⟨x, hsc, hzx⟩ := (mem_cycleFrom_iff σ kj _).mp hent_mem
      have hx_eq_h : x = h := by
        have habs := congrArg Int.natAbs hzx
        rw [natAbs_signedEntry, hph] at habs
        exact Fin.ext (Nat.succ.inj habs)
      subst x
      obtain ⟨u, _, hu_uniq⟩ := existsUnique_isCycleMaxHead_of_sameCycle σ kj
      have hkj_eq : kj = h :=
        (hu_uniq kj ⟨.rfl, hspec.2⟩).trans (hu_uniq h ⟨hsc, hmax⟩).symm
      rw [← hkj_eq]
      simp only [klist, List.mem_map, List.mem_attach, true_and]
      exact ⟨⟨p.1, List.mem_range.mpr hp1⟩, rfl⟩
  have hklist_pw : klist.Pairwise (fun a b ↦ signedEntry σ a ≤ signedEntry σ b) := by
    have hp_cs := hcan.2.2
    rw [hcs_map, List.map_map] at hp_cs
    have hmap_eq : List.map ((fun c ↦ c.getD 0 0) ∘ cycleFrom σ) klist =
        klist.map (signedEntry σ) := by
      congr 1; funext k; exact getD_zero_cycleFrom σ k
    rw [hmap_eq, List.pairwise_map] at hp_cs
    exact hp_cs.imp le_of_lt
  have hheads_pw : heads.Pairwise (fun a b ↦ signedEntry σ a ≤ signedEntry σ b) := by
    have hpw := List.pairwise_mergeSort (le := leB)
      (fun a b c hab hbc ↦ by
        dsimp [leB] at hab hbc ⊢; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by dsimp [leB]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((List.finRange n).filter (isCycleMaxHead σ))
    exact hpw.imp (fun {a b} hab ↦ by dsimp [leB] at hab; exact of_decide_eq_true hab)
  have hk_eq : klist = heads :=
    hklist_perm.eq_of_pairwise
      (fun a b _ _ h1 h2 ↦ signedEntry_injective σ (le_antisymm h1 h2))
      hklist_pw hheads_pw
  change cs = heads.map (cycleFrom σ)
  rw [hcs_map, hk_eq]

end CanonicalDecomp

section LtrMaxima

/-- Auxiliary accumulator for splitting a word at strict left-to-right maxima. -/
@[expose] def splitLtrAux (curHead : ℤ) (curRev : List ℤ) : List ℤ → List (List ℤ)
  | [] => [curHead :: curRev.reverse]
  | y :: ys =>
    if curHead < y then
      (curHead :: curRev.reverse) :: splitLtrAux y [] ys
    else
      splitLtrAux curHead (y :: curRev) ys

/-- Split a list of integers into nonempty cycles beginning at each strict left-to-right maximum
(`main.tex:298-300, 320-321`). -/
@[expose] def ltrMaximaSplit : List ℤ → List (List ℤ)
  | [] => []
  | x :: xs => splitLtrAux x [] xs

/-- Concatenate cycles `cs` with the final maximum `n + 1` (`main.tex:855-856`). -/
@[expose] def concatWithMax (n : ℕ) (cs : List (List ℤ)) : List ℤ :=
  cs.flatten ++ [(n + 1 : ℤ)]

@[simp] theorem flatten_splitLtrAux (curHead : ℤ) (curRev ys : List ℤ) :
    (splitLtrAux curHead curRev ys).flatten = curHead :: (curRev.reverse ++ ys) := by
  induction ys generalizing curHead curRev with
  | nil => simp [splitLtrAux]
  | cons y ys ih =>
    unfold splitLtrAux
    by_cases hlt : curHead < y <;> simp [hlt, ih]

@[simp] theorem flatten_ltrMaximaSplit (l : List ℤ) :
    (ltrMaximaSplit l).flatten = l := by
  cases l with
  | nil => rfl
  | cons x xs => simp [ltrMaximaSplit]

theorem ne_nil_of_mem_ltrMaximaSplit {l : List ℤ} {c : List ℤ} (hc : c ∈ ltrMaximaSplit l) :
    c ≠ [] := by
  cases l with
  | nil => simp [ltrMaximaSplit] at hc
  | cons x xs =>
    have haux : ∀ (h : ℤ) (rev ys : List ℤ), ∀ c ∈ splitLtrAux h rev ys, c ≠ [] := by
      intro h rev ys
      induction ys generalizing h rev with
      | nil =>
        intro c hc'
        simp only [splitLtrAux, List.mem_singleton] at hc'
        subst hc'
        simp
      | cons y ys ih =>
        intro c hc'
        unfold splitLtrAux at hc'
        by_cases hlt : h < y
        · rw [ite_eq_left hlt, List.mem_cons] at hc'
          rcases hc' with rfl | hmem
          · simp
          · exact ih y [] c hmem
        · rw [ite_eq_right hlt] at hc'
          exact ih h (y :: rev) c hc'
    exact haux x [] xs c hc

theorem isCanonicalCycleDecomp_ltrMaximaSplit {n : ℕ} {l : List ℤ}
    (hnd : (l.map Int.natAbs).Nodup) (hlen : l.length = n)
    (hbds : ∀ z ∈ l, 1 ≤ z.natAbs ∧ z.natAbs ≤ n) :
    IsCanonicalCycleDecomp n (ltrMaximaSplit l) := by
  have hl_nodup : l.Nodup := List.Nodup.of_map Int.natAbs hnd
  refine ⟨⟨fun c hc ↦ ne_nil_of_mem_ltrMaximaSplit hc, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using hnd
  · simpa using hlen
  · simpa using hbds
  · intro c hc z hz
    cases l with
    | nil => simp [ltrMaximaSplit] at hc
    | cons x xs =>
      have haux : ∀ (h : ℤ) (rev ys : List ℤ),
          (h :: (rev.reverse ++ ys)).Nodup →
          (∀ w ∈ rev, w < h) →
          ∀ c ∈ splitLtrAux h rev ys, ∀ z ∈ c.tail, z < c.getD 0 0 := by
        intro h rev ys hnd' hrev
        induction ys generalizing h rev with
        | nil =>
          intro c hc' z hz'
          simp only [splitLtrAux, List.mem_singleton] at hc'
          subst hc'
          simp only [List.tail_cons, List.mem_reverse, List.getD_cons_zero] at hz' ⊢
          exact hrev z hz'
        | cons y ys ih =>
          intro c hc' z hz'
          unfold splitLtrAux at hc'
          by_cases hlt : h < y
          · rw [ite_eq_left hlt, List.mem_cons] at hc'
            rcases hc' with rfl | hmem
            · simp only [List.tail_cons, List.mem_reverse, List.getD_cons_zero] at hz' ⊢
              exact hrev z hz'
            · have hsub : (y :: ys).Nodup :=
                hnd'.sublist ((List.sublist_append_right rev.reverse (y :: ys)).cons h)
              exact ih y [] (by simpa using hsub) (by simp) c hmem z hz'
          · rw [ite_eq_right hlt] at hc'
            have hne : y ≠ h := by
              intro heq; subst heq
              rw [List.nodup_cons] at hnd'
              exact hnd'.1 (List.mem_append_right _ List.mem_cons_self)
            have hnd'' : (h :: ((y :: rev).reverse ++ ys)).Nodup := by
              simpa [List.append_assoc] using hnd'
            refine ih h (y :: rev) hnd'' ?_ c hc' z hz'
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · omega
            · exact hrev w hw'
      exact haux x [] xs (by simpa using hl_nodup) (by simp) c hc z hz
  · cases l with
    | nil => simp [ltrMaximaSplit]
    | cons x xs =>
      have haux : ∀ (h : ℤ) (rev ys : List ℤ),
          ((splitLtrAux h rev ys).map fun c ↦ c.getD 0 0).Pairwise (· < ·) ∧
            ∀ c ∈ splitLtrAux h rev ys, h ≤ c.getD 0 0 := by
        intro h rev ys
        induction ys generalizing h rev with
        | nil => simp [splitLtrAux]
        | cons y ys ih =>
          unfold splitLtrAux
          by_cases hlt : h < y
          · rw [ite_eq_left hlt]
            obtain ⟨hpw, hle⟩ := ih y []
            refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, hpw⟩, ?_⟩
            · rw [List.mem_map] at ha
              obtain ⟨c, hc, rfl⟩ := ha
              exact lt_of_lt_of_le hlt (hle c hc)
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp
              · exact le_of_lt (lt_of_lt_of_le hlt (hle c hc'))
          · rw [ite_eq_right hlt]
            exact ih h (y :: rev)
      exact (haux x [] xs).1

private lemma splitLtrAux_append_of_forall_le (h : ℤ) (rev mid rest : List ℤ)
    (hmid : ∀ z ∈ mid, z ≤ h) :
    splitLtrAux h rev (mid ++ rest) = splitLtrAux h (mid.reverse ++ rev) rest := by
  induction mid generalizing rev with
  | nil => simp
  | cons m ms ih =>
    have hm : ¬ h < m := not_lt.mpr (hmid m List.mem_cons_self)
    simp only [List.cons_append, splitLtrAux, ite_eq_right hm,
      ih (m :: rev) (fun z hz ↦ hmid z (List.mem_cons_of_mem m hz)),
      List.reverse_cons, List.append_assoc, List.nil_append]

/-- Splitting the flattened word of a canonical cycle decomposition at left-to-right maxima
recovers `cs` verbatim. -/
theorem ltrMaximaSplit_flatten_of_isCanonicalCycleDecomp {n : ℕ} {cs : List (List ℤ)}
    (hcan : IsCanonicalCycleDecomp n cs) :
    ltrMaximaSplit cs.flatten = cs := by
  have hrec : ∀ cs' : List (List ℤ),
      (∀ c ∈ cs', c ≠ []) →
      (∀ c ∈ cs', ∀ z ∈ c.tail, z < c.getD 0 0) →
      (cs'.map fun c ↦ c.getD 0 0).Pairwise (· < ·) →
      ltrMaximaSplit cs'.flatten = cs' := by
    intro cs'
    induction cs' with
    | nil => intros; rfl
    | cons c cs' ih =>
      intro hne htail hpw
      cases c with
      | nil => exact absurd rfl (hne [] List.mem_cons_self)
      | cons h t =>
        have ht_le : ∀ z ∈ t, z ≤ h := fun z hz ↦
          le_of_lt (htail (h :: t) List.mem_cons_self z hz)
        cases cs' with
        | nil =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ltrMaximaSplit]
          simpa [splitLtrAux] using splitLtrAux_append_of_forall_le h [] t [] ht_le
        | cons c' cs'' =>
          cases c' with
          | nil => exact absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
          | cons h' t' =>
            have hh_lt : h < h' := by
              rw [List.map_cons, List.map_cons, List.pairwise_cons] at hpw
              exact hpw.1 h' List.mem_cons_self
            simp only [List.flatten_cons, List.cons_append, ltrMaximaSplit]
            rw [splitLtrAux_append_of_forall_le h [] t (h' :: (t' ++ cs''.flatten)) ht_le]
            simp only [List.append_nil, splitLtrAux, ite_eq_left hh_lt, List.reverse_reverse]
            congr 1
            exact ih (fun d hd ↦ hne d (List.mem_cons_of_mem _ hd))
              (fun d hd ↦ htail d (List.mem_cons_of_mem _ hd))
              (List.pairwise_cons.mp hpw).2
  exact hrec cs hcan.1.1 hcan.2.1 hcan.2.2

/-- Example 2.4 (`main.tex:196-198`): canonical cycle notation of $\sigma = (-3, 2, 1)(-5, -4)(6)$
is $(-4, -5)(2, 1, -3)(6)$. -/
theorem example_canonical_cycle_verified :
    canonicalCycleDecomp (ofOneLine ![-3, 1, 2, -5, -4, 6]) =
      [[-4, -5], [2, 1, -3], [6]] ∧
    IsCanonicalCycleDecomp 6 [[-4, -5], [2, 1, -3], [6]] := by
  refine ⟨?_, by decide⟩
  symm
  refine eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp (by decide) ?_
  exact SignedPerm.eq_of_forall_signedVal fun i ↦ by
    rw [signedVal_cycleDecompToSignedPerm (by decide), signedVal_ofOneLine _ (by decide)]
    fin_cases i <;> decide

end LtrMaxima

end Papers.arxiv_2508_02432
