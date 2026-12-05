module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Herzinger, Linus Heise, Daniel
   Loebenberger, Matthias Söllner, "Time-Based State-Management of Hash-Based Signature CAs for
   VPN-Authentication", arXiv:2509.11695, https://arxiv.org/abs/2509.11695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Triple-Modular-Redundant (TMR) NTP Time Selection (`arXiv:2509.11695`, §3.2.2)

This module formalizes the redundant NTP time-verification mechanism of Section 3.2.2
(`main.tex:593-623`): querying multiple NTP servers (ideally three, following triple modular
redundancy) and updating the system clock to the timestamp of the server with the smallest
network delay among those whose timestamps form a majority.

Exact-majority filtering on `2b + 1` servers is directly connected to the unauthenticated
`(b + 1)`-multiplicity candidate filter `Cslib.Distributed.ByzantineQuorum.maskingCandidates`
and its soundness theorem `maskingCandidates_sound`.

## Main definitions

* `Papers.arxiv_2509_11695.NtpSample`: NTP server reply pairing a timestamp with its
  measured network delay (`main.tex:606-608`).
* `Papers.arxiv_2509_11695.exactMajorityPool`, `tolMajorityPool`: exact and
  tolerance-bounded majority-supported server pools.
* `Papers.arxiv_2509_11695.selectMinDelayFin`, `tmrSelectNtp`: computable minimum-delay
  selectors over a majority pool and the 3-server TMR specialization.

## Main results

* `exactMajorityPool_sound`: soundness of exact-majority filtering via
  `Cslib.Distributed.ByzantineQuorum.maskingCandidates_sound`.
* `ntp_exact_majority_min_delay_correct`: exact fault tolerance against up to `b` Byzantine
  NTP servers (`2 * b < n`), immune to delay-`0` forged replies.
* `ntp_tol_majority_min_delay_correct`: bounded-jitter (`ε`) tolerance guarantee returning a
  timestamp within `3 * ε` of true time under up to `b` Byzantine servers.
* `tmr_three_server_single_fault_tolerant`: 3-server TMR specialization tolerating `1`
  compromised server (`main.tex:606-608`).
* `tmr_two_faulty_servers_can_forge`: sharpness theorem showing that compromising `2` of `3`
  unauthenticated NTP servers (e.g., via MitM without NTS; `main.tex:612-618`) enables
  arbitrary forged timestamps.
-/

public section

namespace Papers.arxiv_2509_11695

open Cslib.Distributed.ByzantineQuorum

/-- Response returned by an NTP server, pairing its reported timestamp with its measured
network delay (`main.tex:606-608`). -/
@[ext]
structure NtpSample where
  /-- Timestamp reported by the NTP server. -/
  timestamp : ℕ
  /-- Measured network delay of the NTP query. -/
  delay : ℕ
  deriving DecidableEq, Repr

/-- Symmetric absolute distance `|a - b|` on `ℕ`. -/
@[expose]
def natDist (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

/-- `natDist a a = 0`. -/
@[simp]
theorem natDist_self (a : ℕ) : natDist a a = 0 := by
  simp [natDist]

/-- Symmetry of `natDist`. -/
theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist
  omega

/-- `natDist a b = 0` iff `a = b`. -/
theorem natDist_eq_zero_iff (a b : ℕ) : natDist a b = 0 ↔ a = b := by
  unfold natDist
  omega

/-- Triangle inequality for `natDist`. -/
theorem natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  omega

/-- Embedding an NTP sample vector into `Cslib.Distributed.ByzantineQuorum.TimestampedVal`
by projecting onto timestamps. -/
@[expose]
def ntpToRegister {P : Type*} (resp : P → NtpSample) (u : P) :
    TimestampedVal ℕ Unit :=
  ⟨(resp u).timestamp, ()⟩

/-- Pool of NTP servers whose exact timestamp is supported by at least `b + 1` servers,
defined directly via `Cslib.Distributed.ByzantineQuorum.maskingCandidates`. -/
@[expose]
def exactMajorityPool {P : Type*} [Fintype P]
    (b : ℕ) (resp : P → NtpSample) : Finset P :=
  Finset.univ.filter fun u ↦
    ntpToRegister resp u ∈ maskingCandidates b Finset.univ (ntpToRegister resp)

/-- Pool of NTP servers whose timestamp agrees within tolerance `δ` with at least `b + 1`
servers. -/
@[expose]
def tolMajorityPool {P : Type*} [Fintype P]
    (b δ : ℕ) (resp : P → NtpSample) : Finset P :=
  Finset.univ.filter fun u ↦
    b + 1 ≤ (Finset.univ.filter fun v ↦
      natDist (resp u).timestamp (resp v).timestamp ≤ δ).card

/-- Predicate characterizing a minimum-delay server `u` selected from `pool`
(`main.tex:607-608`). -/
@[expose]
def IsMinDelaySelection {P : Type*} (pool : Finset P) (resp : P → NtpSample) (u : P) : Prop :=
  u ∈ pool ∧ ∀ v ∈ pool, (resp u).delay ≤ (resp v).delay

/-- Choose the lower-delay candidate between an optional accumulator and a new NTP server. -/
@[expose]
def pickMinDelay {P : Type*} (resp : P → NtpSample)
    (acc : Option P) (v : P) : Option P :=
  match acc with
  | none => some v
  | some u => if (resp v).delay < (resp u).delay then some v else some u

private lemma foldl_pickMinDelay_spec {P : Type*} (resp : P → NtpSample) :
    ∀ (l : List P) (acc : Option P),
      match l.foldl (pickMinDelay resp) acc with
      | none => acc = none ∧ l = []
      | some w =>
        (acc = some w ∨ w ∈ l) ∧
        (∀ u, acc = some u → (resp w).delay ≤ (resp u).delay) ∧
        (∀ v ∈ l, (resp w).delay ≤ (resp v).delay) := by
  intro l
  induction l with
  | nil =>
    intro acc
    cases acc with
    | none => exact ⟨rfl, rfl⟩
    | some u =>
      exact ⟨Or.inl rfl, fun _ h ↦ by cases h; exact le_rfl, fun _ hv ↦ nomatch hv⟩
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    have hrec := ih (pickMinDelay resp acc x)
    cases hfold : xs.foldl (pickMinDelay resp) (pickMinDelay resp acc x) with
    | none =>
      rw [hfold] at hrec
      cases acc with
      | none => simp [pickMinDelay] at hrec
      | some u =>
        simp only [pickMinDelay] at hrec
        split_ifs at hrec <;> simp at hrec
    | some w =>
      rw [hfold] at hrec
      rcases hrec with ⟨hmem, hacc, hxs⟩
      cases acc with
      | none =>
        simp only [pickMinDelay] at hmem hacc
        have hw_mem : w ∈ x :: xs := by
          rcases hmem with h | h
          · cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem x h
        refine ⟨Or.inr hw_mem, (fun _ h ↦ by cases h), ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hacc _ rfl
        · exact hxs v hv'
      | some u =>
        simp only [pickMinDelay] at hmem hacc
        split_ifs at hmem hacc with hlt
        · have hw_or : some u = some w ∨ w ∈ x :: xs := by
            rcases hmem with h | h
            · cases h; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem x h)
          refine ⟨hw_or, ?_, ?_⟩
          · intro u' hu'
            cases hu'
            exact le_trans (hacc x rfl) (Nat.le_of_lt hlt)
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hacc _ rfl
            · exact hxs v hv'
        · have hw_or : some u = some w ∨ w ∈ x :: xs := by
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem x h)
          refine ⟨hw_or, ?_, ?_⟩
          · intro u' hu'
            cases hu'
            exact hacc u rfl
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact le_trans (hacc u rfl) (Nat.le_of_not_lt hlt)
            · exact hxs v hv'

/-- Computable minimum-delay server selector over a `Finset (Fin n)` pool. -/
@[expose]
def selectMinDelayFin {n : ℕ} (pool : Finset (Fin n)) (resp : Fin n → NtpSample) :
    Option (Fin n) :=
  ((List.finRange n).filter fun u ↦ decide (u ∈ pool)).foldl (pickMinDelay resp) none

/-- Computable 3-server TMR NTP timestamp selector (`main.tex:606-608`): selects the timestamp
of the minimum-delay server among the exact-majority pool (`≥ 2` matching servers out of `3`). -/
@[expose]
def tmrSelectNtp (resp : Fin 3 → NtpSample) : Option ℕ :=
  (selectMinDelayFin (exactMajorityPool 1 resp) resp).map fun u ↦ (resp u).timestamp

/-- Whenever `pool` is nonempty, `selectMinDelayFin pool resp` returns `some u` for a server
`u` satisfying `IsMinDelaySelection pool resp u`. -/
theorem selectMinDelayFin_spec {n : ℕ} {pool : Finset (Fin n)} {resp : Fin n → NtpSample}
    (hne : pool.Nonempty) :
    ∃ u, selectMinDelayFin pool resp = some u ∧ IsMinDelaySelection pool resp u := by
  unfold selectMinDelayFin
  set l := (List.finRange n).filter fun u ↦ decide (u ∈ pool)
  have hspec := foldl_pickMinDelay_spec resp l none
  cases hres : l.foldl (pickMinDelay resp) none with
  | none =>
    rw [hres] at hspec
    rcases hne with ⟨v, hv⟩
    have hv_mem : v ∈ l := by
      simp [l, hv]
    rw [hspec.2] at hv_mem
    cases hv_mem
  | some u =>
    rw [hres] at hspec
    rcases hspec with ⟨hmem, _, hmin⟩
    have hu_in_l : u ∈ l := by
      rcases hmem with h | h
      · cases h
      · exact h
    have hu_pool : u ∈ pool := by
      simpa [l] using hu_in_l
    refine ⟨u, rfl, hu_pool, ?_⟩
    intro v hv
    apply hmin v
    simp [l, hv]

/-- **Soundness of exact-majority NTP filtering** (via
`Cslib.Distributed.ByzantineQuorum.maskingCandidates_sound`): when at most `b` servers are
faulty (`F.card ≤ b`) and all honest servers `v ∉ F` report `tStar`, every server in
`exactMajorityPool b resp` reports `tStar`. -/
theorem exactMajorityPool_sound {P : Type*} [Fintype P]
    {b tStar : ℕ} {F : Finset P} (hF : F.card ≤ b) {resp : P → NtpSample}
    (hhonest : ∀ v, v ∉ F → (resp v).timestamp = tStar)
    {u : P} (hu : u ∈ exactMajorityPool b resp) :
    (resp u).timestamp = tStar := by
  have hcand : ntpToRegister resp u ∈ maskingCandidates b Finset.univ (ntpToRegister resp) :=
    (Finset.mem_filter.mp hu).2
  obtain ⟨v, _, hvF, hveq⟩ := maskingCandidates_sound hF hcand
  have hts : (resp v).timestamp = (resp u).timestamp := congrArg TimestampedVal.ts hveq
  rw [← hts, hhonest v hvF]

/-- Under `2 * b < Fintype.card P` and `F.card ≤ b`, every honest server belongs to
`exactMajorityPool b resp` when all honest servers report `tStar`. -/
theorem mem_exactMajorityPool_of_honest {P : Type*} [Fintype P]
    {b tStar : ℕ} {F : Finset P} (hn : 2 * b < Fintype.card P) (hF : F.card ≤ b)
    {resp : P → NtpSample} (hhonest : ∀ v, v ∉ F → (resp v).timestamp = tStar)
    {u : P} (hu : u ∉ F) :
    u ∈ exactMajorityPool b resp := by
  classical
  rw [exactMajorityPool, Finset.mem_filter]
  refine ⟨Finset.mem_univ u, ?_⟩
  rw [mem_maskingCandidates_iff]
  have hsub : Finset.univ \ F ⊆
      Finset.univ.filter (fun v ↦ ntpToRegister resp v = ntpToRegister resp u) := by
    intro v hv
    have hvF : v ∉ F := (Finset.mem_sdiff.mp hv).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    ext
    simp only [ntpToRegister]
    rw [hhonest v hvF, hhonest u hu]
  have hcard_sdiff : b + 1 ≤ (Finset.univ \ F).card := by
    have hsdiff : (Finset.univ \ F).card = Fintype.card P - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  exact le_trans hcard_sdiff (Finset.card_le_card hsub)

/-- **Exact-Majority Minimum-Delay NTP Fault-Tolerance Theorem** (`main.tex:606-608`):
with `n` NTP servers (`2 * b < n`), at most `b` Byzantine servers `F`, and all honest servers
reporting true time `tStar`, selecting the minimum-delay server from `exactMajorityPool b resp`
always succeeds, outputs `tStar`, and has delay at most every honest server's delay — even if
faulty servers advertise `delay = 0` with forged timestamps. -/
theorem ntp_exact_majority_min_delay_correct {n b tStar : ℕ} {F : Finset (Fin n)}
    (hn : 2 * b < n) (hF : F.card ≤ b) {resp : Fin n → NtpSample}
    (hhonest : ∀ v, v ∉ F → (resp v).timestamp = tStar) :
    ∃ u, selectMinDelayFin (exactMajorityPool b resp) resp = some u ∧
      (resp u).timestamp = tStar ∧
      ∀ v, v ∉ F → (resp u).delay ≤ (resp v).delay := by
  have hn' : 2 * b < Fintype.card (Fin n) := by simpa using hn
  have hhonest_nonempty : (Finset.univ \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : (Finset.univ \ F).card = 0 := by rw [hemp]; rfl
    have hsdiff : (Finset.univ \ F).card = n - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₀, hv₀⟩ := hhonest_nonempty
  have hv₀_pool : v₀ ∈ exactMajorityPool b resp :=
    mem_exactMajorityPool_of_honest hn' hF hhonest (Finset.mem_sdiff.mp hv₀).2
  obtain ⟨u, hsel, hu_pool, hu_min⟩ := selectMinDelayFin_spec ⟨v₀, hv₀_pool⟩
  refine ⟨u, hsel, exactMajorityPool_sound hF hhonest hu_pool, ?_⟩
  intro v hvF
  exact hu_min v (mem_exactMajorityPool_of_honest hn' hF hhonest hvF)

/-- **Tolerance-Bounded (`ε`-jitter) Majority Minimum-Delay NTP Theorem** (`main.tex:606-608`):
with `n` NTP servers (`2 * b < n`), at most `b` Byzantine servers `F`, honest servers within
jitter `ε` of true time `tStar`, and majority matching tolerance `δ = 2 * ε`, minimum-delay
selection from `tolMajorityPool b (2 * ε) resp` always succeeds, returns a timestamp within
`3 * ε` of `tStar`, and achieves delay at most every honest server's delay. -/
theorem ntp_tol_majority_min_delay_correct {n b tStar ε : ℕ} {F : Finset (Fin n)}
    (hn : 2 * b < n) (hF : F.card ≤ b) {resp : Fin n → NtpSample}
    (hhonest : ∀ v, v ∉ F → natDist (resp v).timestamp tStar ≤ ε) :
    ∃ u, selectMinDelayFin (tolMajorityPool b (2 * ε) resp) resp = some u ∧
      natDist (resp u).timestamp tStar ≤ 3 * ε ∧
      ∀ v, v ∉ F → (resp u).delay ≤ (resp v).delay := by
  have hhonest_mem : ∀ w, w ∉ F → w ∈ tolMajorityPool b (2 * ε) resp := by
    intro w hwF
    rw [tolMajorityPool, Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    have hsub : Finset.univ \ F ⊆
        Finset.univ.filter (fun v ↦ natDist (resp w).timestamp (resp v).timestamp ≤ 2 * ε) := by
      intro v hv
      have hvF : v ∉ F := (Finset.mem_sdiff.mp hv).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      have htri := natDist_triangle (resp w).timestamp tStar (resp v).timestamp
      have hw' := hhonest w hwF
      have hv' : natDist tStar (resp v).timestamp ≤ ε := by
        rw [natDist_comm]
        exact hhonest v hvF
      omega
    have hsdiff : (Finset.univ \ F).card = n - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcard : b + 1 ≤ (Finset.univ \ F).card := by omega
    exact le_trans hcard (Finset.card_le_card hsub)
  have hhonest_nonempty : (Finset.univ \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : (Finset.univ \ F).card = 0 := by rw [hemp]; rfl
    have hsdiff : (Finset.univ \ F).card = n - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₀, hv₀⟩ := hhonest_nonempty
  obtain ⟨u, hsel, hu_pool, hu_min⟩ :=
    selectMinDelayFin_spec ⟨v₀, hhonest_mem v₀ (Finset.mem_sdiff.mp hv₀).2⟩
  have hagree : b + 1 ≤ (Finset.univ.filter fun v ↦
      natDist (resp u).timestamp (resp v).timestamp ≤ 2 * ε).card :=
    (Finset.mem_filter.mp hu_pool).2
  set S := Finset.univ.filter fun v ↦ natDist (resp u).timestamp (resp v).timestamp ≤ 2 * ε
  have hS_not_sub_F : ¬ S ⊆ F := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwS, hwF⟩ := Finset.not_subset.mp hS_not_sub_F
  have huw : natDist (resp u).timestamp (resp w).timestamp ≤ 2 * ε :=
    (Finset.mem_filter.mp hwS).2
  have hwt : natDist (resp w).timestamp tStar ≤ ε := hhonest w hwF
  have hut : natDist (resp u).timestamp tStar ≤ 3 * ε := by
    have htri := natDist_triangle (resp u).timestamp (resp w).timestamp tStar
    omega
  exact ⟨u, hsel, hut, fun v hvF ↦ hu_min v (hhonest_mem v hvF)⟩

/-- **Triple Modular Redundancy (3-Server) NTP Single-Fault Tolerance** (`main.tex:606-608`):
with 3 NTP servers and at most 1 compromised server, `tmrSelectNtp` always recovers the exact
honest timestamp `tStar`. -/
theorem tmr_three_server_single_fault_tolerant {tStar : ℕ} {F : Finset (Fin 3)}
    (hF : F.card ≤ 1) {resp : Fin 3 → NtpSample}
    (hhonest : ∀ v, v ∉ F → (resp v).timestamp = tStar) :
    tmrSelectNtp resp = some tStar := by
  obtain ⟨u, hsel, hts, _⟩ := ntp_exact_majority_min_delay_correct (n := 3) (b := 1)
    (by decide) hF hhonest
  simp [tmrSelectNtp, hsel, hts]

/-- **Sharpness / Unauthenticated NTP MitM Vulnerability** (`main.tex:612-618`):
if an adversary compromises `2` of the `3` NTP servers (e.g., via MitM on unauthenticated
OpenNTP without NTS), `tmrSelectNtp` can be forced to output any arbitrary forged timestamp
`tAdv`, even when the remaining honest server reports `tHonest`. -/
theorem tmr_two_faulty_servers_can_forge (tHonest tAdv : ℕ) :
    ∃ resp : Fin 3 → NtpSample,
      (resp 0).timestamp = tHonest ∧ tmrSelectNtp resp = some tAdv := by
  refine ⟨fun i ↦ if i = 0 then ⟨tHonest, 1⟩ else ⟨tAdv, 5⟩, rfl, ?_⟩
  have hF : ({(0 : Fin 3)} : Finset (Fin 3)).card ≤ 1 := by decide
  exact tmr_three_server_single_fault_tolerant (tStar := tAdv) hF (fun v hv ↦ by
    have hne : v ≠ 0 := by simpa using hv
    simp [hne])

end Papers.arxiv_2509_11695
