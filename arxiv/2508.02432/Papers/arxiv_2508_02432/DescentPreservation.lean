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

public import «Papers».arxiv_2508_02432.SwapDescents

/-!
# Termination, Order/Swap Invariant Preservation, and Descent Preservation

Formalization of Sections 3.2 and 3.3 (`main.tex:707-833`) of Kevin Liu, *Descent sets of cyclic
permutations in types B and D* (`arXiv:2508.02432`), under standard Lean axioms: while-loop
termination and invariants (`\label{thm:order_swap}`), canonicality (`\label{cor:canonical}`),
repaired positive-descent preservation (`\label{lem:descents_preserved}`) with counterexample on
`\label{ex:phi}`, position-$0$ analysis (`\label{lem:nodescent0preserved}`,
`\label{cor:nodescent0preserved}`, `\label{lem:descent0}`, `\label{cor:descent0}`), and full
descent preservation (`\label{thm:descents_preserved}`) plus `negStat` bounds.
-/

public section

namespace Papers.arxiv_2508_02432

section PrivateHelpers

private lemma ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma mk_mem_allPositions {cs : List (List ℤ)} {i r : ℕ} (hi : i < cs.length)
    (hr : r < (cs.getD i []).length) : (i, r) ∈ allPositions cs :=
  (mem_allPositions_iff cs (i, r)).mpr ⟨hi, hr⟩
private lemma cycle_len_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {k : ℕ}
    (hk : k < cs.length) : 0 < (cs.getD k []).length := by
  simp [List.length_pos_iff, List.getD_eq_getElem?_getD, hk, hcd.1 _ (List.getElem_mem hk)]
private lemma cycle_len_le {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) (j : ℕ) :
    (cs.getD j []).length ≤ n := by
  by_cases hj : j < cs.length
  · rw [show cs.getD j [] = cs[j] by simp [List.getD_eq_getElem?_getD, hj], ← hcd.2.2.1]
    exact List.Sublist.length_le (List.sublist_flatten_of_mem (List.getElem_mem hj))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
private lemma isLastPos_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : IsLastPos cs (i, (cs.getD i []).length - 1) :=
  ⟨mk_mem_allPositions hi (Nat.sub_lt (cycle_len_pos hcd hi) Nat.zero_lt_one),
    by dsimp; have := cycle_len_pos hcd hi; omega⟩
private lemma entryAt_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : entryAt cs (i, (cs.getD i []).length - 1) = cycleLast cs i :=
  entryAt_of_isLastPos (isLastPos_last hcd hi)
private lemma entryAt_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    1 ≤ (entryAt cs p).natAbs ∧ (entryAt cs p).natAbs ≤ n :=
  hcd.2.2.2 _ (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)
private lemma cycleLast_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {i : ℕ} (hi : i < cs.length) : 1 ≤ (cycleLast cs i).natAbs ∧ (cycleLast cs i).natAbs ≤ n :=
  entryAt_last hcd hi ▸ entryAt_natAbs_bds hcd (isLastPos_last hcd hi).1
private lemma evalSigned_entryAt_natAbs {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) : evalSigned (cycleDecompToSignedPerm n cs)
      (entryAt cs p).natAbs = nextAtPos cs p :=
  let hb := entryAt_natAbs_bds hcd hp
  (evalSigned_cycleDecompToSignedPerm hcd hb.1 hb.2).trans (cycleNextVal_entryAt hcd hp)
private lemma evalSigned_natAbs_bds {m : ℕ} (τ : SignedPerm m) {a : ℕ} (ha1 : 1 ≤ a)
    (ham : a ≤ m) : 1 ≤ (evalSigned τ a).natAbs ∧ (evalSigned τ a).natAbs ≤ m := by
  rw [evalSigned_of_mem ha1 ham, SignedPerm.natAbs_signedVal]; exact ⟨by omega, by omega⟩
private lemma evalSigned_ne_zero {m : ℕ} (τ : SignedPerm m) {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    evalSigned τ a ≠ 0 := fun h ↦ absurd (h ▸ (evalSigned_natAbs_bds τ ha1 ham).1) (by decide)

end PrivateHelpers

section WhileLoopTerminationAndOrderSwap

/-- Decreasing fuel potential for `alg1While1`: `n - |z|` when `0 < z * ε`, else `|z| - 1`. -/
@[expose] def whileFuelPot (n : ℕ) (z ε : ℤ) : ℕ :=
  if 0 < z * ε then n - z.natAbs else z.natAbs - 1

lemma whileFuelPot_def (n : ℕ) (z ε : ℤ) :
    whileFuelPot n z ε = if 0 < z * ε then n - z.natAbs else z.natAbs - 1 := rfl

/-- When `swapPred n π σ |z| |z + ε| = true` with `ε ∈ {-1, 1}` and `1 ≤ |z| ≤ n`, `z + ε`
stays in `{1, ..., n}` with the same sign as `z`, and `whileFuelPot` drops by `1`. -/
theorem whileFuelPot_step_of_swapPred {n : ℕ} {π : SignedPerm (n + 1)} {σ : SignedPerm n}
    {z ε : ℤ} (hε : ε = -1 ∨ ε = 1) (hz1 : 1 ≤ z.natAbs) (hzn : z.natAbs ≤ n)
    (hsp : swapPred n π σ z.natAbs (z + ε).natAbs = true) :
    (1 ≤ (z + ε).natAbs ∧ (z + ε).natAbs ≤ n) ∧ z.sign = (z + ε).sign ∧
      whileFuelPot n (z + ε) ε + 1 = whileFuelPot n z ε ∧ whileFuelPot n z ε < n := by
  obtain ⟨_, _, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp; simp only [whileFuelPot_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz <;> rcases hε with rfl | rfl <;> try simp at hz1
  all_goals first | rw [Int.sign_eq_neg_one_of_neg hz, Int.sign_eq_neg_one_of_neg (by omega)]
                  | rw [Int.sign_eq_one_of_pos hz, Int.sign_eq_one_of_pos (by omega)]
  all_goals first | rw [ite_t (by nlinarith), ite_t (by nlinarith)]
                  | rw [ite_f (by nlinarith), ite_f (by nlinarith)]
  all_goals exact ⟨⟨by omega, by omega⟩, rfl, by omega, by omega⟩

/-- After an `alg1While2` step on `(z, z + ε)` (`ε ∈ {-1, 1}`), cycle `j` ends at `z + ε`. -/
theorem cycleLast_alg1While2_eq_add_eps {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hε : ε = -1 ∨ ε = 1)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    cycleLast (alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs) j =
      cycleLast cs j + ε := by
  dsimp only [alg1While2]; set z := cycleLast cs j
  obtain ⟨hj, _, _, _, _, _, _, _, _, hay, _, _, _, hs1, _, _, _, _, _, hswp, _⟩ :=
    alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hcd' := isCycleDecomp_alg1While2WithPairs (n := n) (π := π) (j := j) (fuel := n)
    hop.isCycleDecomp z.natAbs (z + ε).natAbs
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj; have hsw0 := (hswp 0 hs1).1
  simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, hay] at hsw0
  rw [← entryAt_last hcd' (length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs ▸ hj),
    length_getD_alg1While2WithPairs, hsw0, swapAbsVal_def, ite_t rfl,
    (whileFuelPot_step_of_swapPred hε hz_bds.1 hz_bds.2 hsp).2.1, Int.sign_mul_natAbs]

private lemma forBoundaryInv_succ_of_parts {n j : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {swapped : Finset ℕ}
    (hop_j : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hop_j1 : OrderProperties n π (alg1InitCycles n π) (j + 1) cs swapped)
    (hlast : ∀ i, j + 1 ≤ i → i < cs.length → (cycleLast cs i).natAbs ∉ swapped)
    (hord : ∀ q₁ q₂ : ℕ × ℕ, q₁ ∈ allPositions cs → q₂ ∈ allPositions cs → j + 1 ≤ q₁.1 →
      j + 1 ≤ q₂.1 → (entryAt cs q₁ < entryAt cs q₂ ↔
        entryAt (alg1InitCycles n π) q₁ < entryAt (alg1InitCycles n π) q₂)) :
    ForBoundaryInv n (j + 1) π cs swapped := by
  refine ⟨hlast, fun d hd1 hdn hmem ↦ ?_, hord⟩; set σ := cycleDecompToSignedPerm n cs
  have hle : ∀ {a b : ℕ} {p₁ : ℕ × ℕ}, j + 1 ≤ p₁.1 → IsLastPos cs p₁ →
      (entryAt cs p₁).natAbs = a → evalSigned σ a < evalSigned σ b →
      1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → a ∉ swapped ∧ b ∉ swapped :=
    fun {a b p₁} hp1 hl1 ha1 hsig ha_1 ha_n hb_1 hb_n ↦ by
      have hp1_lt := ((mem_allPositions_iff cs p₁).mp hl1.1).1
      have hj1 : j + 1 < cs.length := Nat.lt_of_le_of_lt hp1 hp1_lt
      have hhead_le_a : cycleHead cs (j + 1) ≤ evalSigned σ a := by
        rw [← ha1, evalSigned_entryAt_natAbs hop_j.isCycleDecomp hl1.1,
          nextAtPos_of_isLastPos hl1]
        exact (eq_or_lt_of_le hp1).elim (· ▸ le_rfl) (le_of_lt <| hop_j.op_first.1 _ _ · hp1_lt)
      exact ⟨(hop_j.op_large a ha_1 ha_n (j + 1) le_rfl hj1).2 hhead_le_a |>.2,
        (hop_j.op_large b hb_1 hb_n (j + 1) le_rfl hj1).2 (le_trans hhead_le_a hsig.le) |>.2⟩
  rcases hop_j1.op_descents d hd1 hdn hmem with
    ⟨_, _, hp1, hl1, ha1, _, _, _, _, hsig⟩ | ⟨_, _, hp1, hl1, ha1, _, _, _, _, hsig⟩
  · exact hle hp1 hl1 ha1 hsig hd1 (by omega) (by omega) (by omega)
  · exact (hle hp1 hl1 ha1 hsig (by omega) (by omega) hd1 (by omega)).symm

private lemma alg1ChooseEps_props {n : ℕ} {π : SignedPerm (n + 1)} {cs : List (List ℤ)} {z : ℤ} :
    let ε := alg1ChooseEps n π cs z; let σ := cycleDecompToSignedPerm n cs
    (ε = -1 ∨ ε = 1) ∧
    ((swapPred n π σ z.natAbs (z - 1).natAbs || swapPred n π σ z.natAbs (z + 1).natAbs) = true →
      swapPred n π σ z.natAbs (z + ε).natAbs = true) ∧
    ((swapPred n π σ z.natAbs (z - 1).natAbs || swapPred n π σ z.natAbs (z + 1).natAbs) = false →
      swapPred n π σ z.natAbs (z + ε).natAbs = false ∧
      swapPred n π σ z.natAbs (z - ε).natAbs = false) := by
  dsimp only [alg1ChooseEps]; set σ := cycleDecompToSignedPerm n cs
  have hzm : z + (-1 : ℤ) = z - 1 := by omega
  have hzp : z - (-1 : ℤ) = z + 1 := by omega
  split_ifs with hboth _ hpp
  · exact ⟨Or.inr rfl, fun _ ↦ (Bool.and_eq_true_iff.mp hboth).2,
      fun h ↦ (Bool.or_eq_false_iff.mp h).symm⟩
  · refine ⟨Or.inl rfl, fun _ ↦ hzm ▸ (Bool.and_eq_true_iff.mp hboth).1, fun h ↦ ?_⟩
    rw [hzm, hzp]; exact Bool.or_eq_false_iff.mp h
  · exact ⟨Or.inr rfl, fun _ ↦ hpp, fun h ↦ (Bool.or_eq_false_iff.mp h).symm⟩
  · refine ⟨Or.inl rfl, fun h ↦ hzm ▸ (Bool.or_eq_true _ _ |>.mp h).resolve_right hpp, fun h ↦ ?_⟩
    rw [hzm, hzp]; exact Bool.or_eq_false_iff.mp h

/-- Exact set of absolute values swapped during `alg1While1Steps n π j ε fuel cs`. -/
@[expose] def alg1While1Swapped (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (ε : ℤ)
    (fuel : ℕ) (cs : List (List ℤ)) : Finset ℕ :=
  ((alg1While1Steps n π j ε fuel cs).flatMap fun step ↦
    step.2.flatMap fun q ↦ [q.1, q.2]).toFinset

/-- Exact set of absolute values swapped during `for`-loop iteration `j` of Algorithm 1
starting from `cs`. -/
@[expose] def alg1ForStepSwapped (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ)
    (cs : List (List ℤ)) : Finset ℕ :=
  let z := cycleLast cs j
  let σ := cycleDecompToSignedPerm n cs
  let pm := swapPred n π σ z.natAbs (z - 1).natAbs
  let pp := swapPred n π σ z.natAbs (z + 1).natAbs
  if pm || pp then
    let ε := alg1ChooseEps n π cs z
    alg1While1Swapped n π j ε n cs
  else ∅

/-- Exact set of absolute values swapped across `for`-loop iterations `0, ..., j - 1` of
Algorithm 1 prior to `alg1StartOfFor n π j`. -/
@[expose] def alg1SwappedBefore (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) : Finset ℕ :=
  ((List.range j).foldl
    (fun acc idx ↦ (alg1ForStep n π idx acc.1, acc.2 ∪ alg1ForStepSwapped n π idx acc.1))
    (alg1InitCycles n π, (∅ : Finset ℕ))).2

private lemma alg1SwappedBefore_fst (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) :
    ((List.range j).foldl
      (fun acc idx ↦ (alg1ForStep n π idx acc.1, acc.2 ∪ alg1ForStepSwapped n π idx acc.1))
      (alg1InitCycles n π, (∅ : Finset ℕ))).1 = alg1StartOfFor n π j := by
  dsimp only [alg1StartOfFor]
  suffices h : ∀ (idxs : List ℕ) (cs : List (List ℤ)) (sw : Finset ℕ),
      (idxs.foldl (fun acc idx ↦
        (alg1ForStep n π idx acc.1, acc.2 ∪ alg1ForStepSwapped n π idx acc.1)) (cs, sw)).1 =
      idxs.foldl (fun c idx ↦ alg1ForStep n π idx c) cs from h (List.range j) _ _
  intro idxs; induction idxs with
  | nil => intro _ _; rfl
  | cons idx rest ih => intro cs sw; exact ih _ _

/-- Base step for `alg1SwappedBefore`: no entries are swapped before iteration `0`. -/
theorem alg1SwappedBefore_zero (n : ℕ) (π : SignedPerm (n + 1)) :
    alg1SwappedBefore n π 0 = ∅ := rfl

/-- Step recurrence for `alg1SwappedBefore`: iteration `j` adds `alg1ForStepSwapped` at `j`. -/
theorem alg1SwappedBefore_succ (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) :
    alg1SwappedBefore n π (j + 1) =
      alg1SwappedBefore n π j ∪ alg1ForStepSwapped n π j (alg1StartOfFor n π j) := by
  dsimp only [alg1SwappedBefore]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, alg1SwappedBefore_fst]

private def WhileStepInv (n j : ℕ) (π : SignedPerm (n + 1)) (ε : ℤ) (c : List (List ℤ)) :
    Prop :=
  ∃ sw, OrderProperties n π (alg1InitCycles n π) j c sw ∧
    UnchangedOutsideSwapped (alg1InitCycles n π) c sw ∧ SwapProperties n π j c ε ∧
    swapPred n π (cycleDecompToSignedPerm n c) (cycleLast c j).natAbs
      (cycleLast c j + ε).natAbs = true

private def TailOrderOk (n j : ℕ) (π : SignedPerm (n + 1)) (cs : List (List ℤ))
    (sw : Finset ℕ) : Prop :=
  j < cs.length ∧ OrderProperties n π (alg1InitCycles n π) j cs sw ∧
  UnchangedOutsideSwapped (alg1InitCycles n π) cs sw ∧
  (∀ i, j + 1 ≤ i → i < cs.length → (cycleLast cs i).natAbs ∉ sw) ∧
  (∀ q₁ q₂ : ℕ × ℕ, q₁ ∈ allPositions cs → q₂ ∈ allPositions cs → j + 1 ≤ q₁.1 →
    j + 1 ≤ q₂.1 → (entryAt cs q₁ < entryAt cs q₂ ↔
      entryAt (alg1InitCycles n π) q₁ < entryAt (alg1InitCycles n π) q₂))

private def While1Pre (n j : ℕ) (π : SignedPerm (n + 1)) (ε : ℤ) (cs : List (List ℤ))
    (sw : Finset ℕ) : Prop :=
  let σ := cycleDecompToSignedPerm n cs; let z := cycleLast cs j
  (ForBoundaryInv n j π cs sw ∧
    (swapPred n π σ z.natAbs (z - ε).natAbs = true →
      swapPred n π σ z.natAbs (z + ε).natAbs = true →
      evalSigned σ (z - ε).natAbs < evalSigned σ (z + ε).natAbs) ∧
    (swapPred n π σ z.natAbs (z + ε).natAbs = true ∨
      swapPred n π σ z.natAbs (z - ε).natAbs = false)) ∨
  (∃ cp sp, OrderProperties n π (alg1InitCycles n π) j cp sp ∧ SwapProperties n π j cp ε ∧
    swapPred n π (cycleDecompToSignedPerm n cp) (cycleLast cp j).natAbs
      (cycleLast cp j + ε).natAbs = true ∧
    cs = alg1While2 n π j n cp (cycleLast cp j).natAbs (cycleLast cp j + ε).natAbs)

private def While1Post (n j : ℕ) (π : SignedPerm (n + 1)) (ε : ℤ) (fuel : ℕ)
    (cs : List (List ℤ)) (swapped : Finset ℕ) : Prop :=
  let cs' := alg1While1 n π j ε fuel cs; let σ' := cycleDecompToSignedPerm n cs'
  let z' := cycleLast cs' j
  TailOrderOk n j π cs' (swapped ∪ alg1While1Swapped n π j ε fuel cs) ∧
  swapPred n π σ' z'.natAbs (z' + ε).natAbs = false ∧
  swapPred n π σ' z'.natAbs (z' - ε).natAbs = false ∧
  (∀ c ∈ (alg1While1Steps n π j ε fuel cs).map Prod.fst, WhileStepInv n j π ε c) ∧
  (∀ P : List (List ℤ) → Prop, P cs → (∀ c, WhileStepInv n j π ε c → P c →
      P (alg1While2 n π j n c (cycleLast c j).natAbs (cycleLast c j + ε).natAbs)) →
    (∀ c ∈ (alg1While1Steps n π j ε fuel cs).map Prod.fst, P c) ∧ P cs')

private lemma while1_halt_neg_dir {n j : ℕ} {π : SignedPerm (n + 1)} {ε : ℤ}
    (hε : ε = -1 ∨ ε = 1) {cs : List (List ℤ)} {swapped : Finset ℕ}
    (hinv : While1Pre n j π ε cs swapped) (hsp_f : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = false) :
    swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j - ε).natAbs = false := by
  rcases hinv with ⟨_, _, hor⟩ | ⟨cs_p, _, hop_p, hswp_p, hsp_p, rfl⟩
  · exact hor.elim (fun ht ↦ absurd (hsp_f ▸ ht) Bool.false_ne_true) id
  · exact Bool.eq_false_iff.mpr fun ht ↦ hswp_p.sp_descents.1 <| by
      have hdes := ((swapPred_eq_true_iff _ _ _ _ _).mp ht).2.2
      rwa [cycleLast_alg1While2_eq_add_eps hop_p hε hsp_p, add_sub_cancel_right, min_comm] at hdes

private lemma while1_invariant_aux {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {ε : ℤ} (hε : ε = -1 ∨ ε = 1) :
    ∀ (fuel : ℕ) (cs : List (List ℤ)) (swapped : Finset ℕ),
      TailOrderOk n j π cs swapped → While1Pre n j π ε cs swapped →
      (swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs
        (cycleLast cs j + ε).natAbs = true → whileFuelPot n (cycleLast cs j) ε < fuel) →
      While1Post n j π ε fuel cs swapped := by
  intro fuel; induction fuel with
  | zero =>
    intro cs sw htok hinv hfuel
    have hsp_f : swapPred n π _ (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = false :=
      Bool.eq_false_iff.mpr fun ht ↦ absurd (hfuel ht) (Nat.not_lt_zero _)
    have hsw : sw ∪ alg1While1Swapped n π j ε 0 cs = sw := by
      simp [alg1While1Swapped, alg1While1Steps]
    dsimp only [While1Post]; rw [hsw]
    exact ⟨htok, hsp_f, while1_halt_neg_dir hε hinv hsp_f, by simp [alg1While1Steps],
      fun P hP _ ↦ ⟨by simp [alg1While1Steps], hP⟩⟩
  | succ fuel ih =>
    intro cs swapped ⟨hj, hop, hunc, hlast, hord⟩ hinv hfuel
    set σ := cycleDecompToSignedPerm n cs; set z := cycleLast cs j
    by_cases hsp : swapPred n π σ z.natAbs (z + ε).natAbs = true
    · have hswp : SwapProperties n π j cs ε := swapProperties_of_orderProperties hop hε hsp
        (fun hbds hnot ↦ not_sigma_between_of_whileState hπ hε hop hunc hsp hbds hnot
          (hinv.elim (fun h ↦ Or.inl (h.1.last_not_swapped j le_rfl hj)) fun ⟨cp, sp, h⟩ ↦
            Or.inr ⟨cp, sp, ε, hε, h⟩))
        fun hbds hmem ↦ by
          rcases hinv with ⟨_, hlt_fn, _⟩ | ⟨cs_p, _, hop_p, hswp_p, hsp_p, rfl⟩
          · exact hlt_fn ((swapPred_eq_true_iff _ _ _ _ _).mpr
              ⟨by rcases hε with rfl | rfl <;> omega, hbds, hmem⟩) hsp
          · exfalso; rw [cycleLast_alg1While2_eq_add_eps hop_p hε hsp_p, add_sub_cancel_right,
              min_comm] at hmem; exact hswp_p.sp_descents.1 hmem
      set res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
      set cs₁ := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
      set sw₁ := swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset
      have hop₁ := orderProperties_after_whileStep hop hswp hε hsp
      have hunc₁ : UnchangedOutsideSwapped (alg1InitCycles n π) cs₁ sw₁ :=
        unchangedOutsideSwapped_after_whileStep hunc
      have hlen₁ := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
      have hall₁ := allPositions_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
      have hlast₁ : ∀ i, j + 1 ≤ i → i < cs₁.length → (cycleLast cs₁ i).natAbs ∉ sw₁ :=
        fun i hi1 hi ↦ by
          have hi' : i < cs.length := hlen₁ ▸ hi
          obtain ⟨hent, hnot_sw⟩ := hswp.sp_last.1 (i, (cs.getD i []).length - 1)
            (isLastPos_last hop.isCycleDecomp hi') (by omega)
          rw [show cycleLast cs₁ i = cycleLast cs i by
            dsimp only [cs₁, alg1While2, z]; rw [← entryAt_last hop₁.isCycleDecomp hi,
              length_getD_alg1While2WithPairs .., hent, entryAt_last hop.isCycleDecomp hi']]
          exact Finset.notMem_union.mpr ⟨hlast i hi1 hi', List.mem_toFinset.not.mpr hnot_sw⟩
      have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih cs₁ sw₁ ⟨hlen₁ ▸ hj, hop₁, hunc₁, hlast₁,
        fun q₁ q₂ h1 h2 hj1 hj2 ↦ (entryAt_alg1While2_lt_iff_of_ne_cycle hop (hall₁ ▸ h1)
          (hall₁ ▸ h2) (by omega) (by omega)).trans
          (hord q₁ q₂ (hall₁ ▸ h1) (hall₁ ▸ h2) hj1 hj2)⟩
        (Or.inr ⟨cs, swapped, hop, hswp, hsp, rfl⟩) fun _ ↦ by
          have := (whileFuelPot_step_of_swapPred hε hz_bds.1 hz_bds.2 hsp).2.2.1
          have := hfuel hsp; dsimp only [z] at *; rw [cycleLast_alg1While2_eq_add_eps hop hε hsp]
          omega
      have hstep_inv : WhileStepInv n j π ε cs := ⟨swapped, hop, hunc, hswp, hsp⟩
      have hw1 : alg1While1 n π j ε (fuel + 1) cs = alg1While1 n π j ε fuel cs₁ := by
        rw [alg1While1, ite_t hsp]
      have hw2 : alg1While1Steps n π j ε (fuel + 1) cs =
          (cs, res.2) :: alg1While1Steps n π j ε fuel cs₁ := by
        rw [alg1While1Steps]; dsimp only; rw [ite_t hsp]; rfl
      have hsw_eq : swapped ∪ alg1While1Swapped n π j ε (fuel + 1) cs =
          sw₁ ∪ alg1While1Swapped n π j ε fuel cs₁ := by
        simp only [alg1While1Swapped, hw2, List.flatMap_cons, List.toFinset_append,
          ← Finset.union_assoc, sw₁]
      dsimp only [While1Post]; rw [hw1, hsw_eq, hw2, List.map_cons]
      refine ⟨h1, h2, h3, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ hstep_inv) (h4 c),
        fun P hP hstep ↦ let ⟨ha, hb⟩ := h5 P (hstep cs hstep_inv hP) hstep
          ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ hP) (ha c), hb⟩⟩
    · have hsp_f : swapPred n π σ z.natAbs (z + ε).natAbs = false := Bool.eq_false_iff.mpr hsp
      have hst : alg1While1Steps n π j ε (fuel + 1) cs = [] := by
        rw [alg1While1Steps, ite_f hsp]
      have hsw_eq : swapped ∪ alg1While1Swapped n π j ε (fuel + 1) cs = swapped := by
        simp [alg1While1Swapped, hst]
      dsimp only [While1Post]
      rw [alg1While1, ite_f hsp, hst, hsw_eq, List.map_nil]
      exact ⟨⟨hj, hop, hunc, hlast, hord⟩, hsp_f, while1_halt_neg_dir hε hinv hsp_f,
        by simp, fun P hP _ ↦ ⟨by simp, hP⟩⟩

private lemma while1_from_boundary {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {cs : List (List ℤ)} {swapped : Finset ℕ}
    (hj : j < cs.length) (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped)
    (hfb : ForBoundaryInv n j π cs swapped) :
    let ε := alg1ChooseEps n π cs (cycleLast cs j)
    (ε = -1 ∨ ε = 1) ∧ While1Post n j π ε n cs swapped := by
  intro ε; set z := cycleLast cs j; set σ := cycleDecompToSignedPerm n cs
  obtain ⟨hε, htrue, hfalse⟩ := alg1ChooseEps_props (n := n) (π := π) (cs := cs) (z := z)
  have hinv : While1Pre n j π ε cs swapped := Or.inl ⟨hfb, fun hspm hspp ↦ by
    dsimp only [ε] at hε hspm hspp; rcases hε with h | h <;> rw [h] at hspm hspp
    · exact evalSigned_zme_lt_zpe_of_forBoundaryInv hπ hop hunc hfb
        (by rwa [show z + (-1 : ℤ) = z - 1 by omega] at hspp)
        (by rwa [show z - (-1 : ℤ) = z + 1 by omega] at hspm)
    · exact evalSigned_zme_lt_zpe_of_forBoundaryInv hπ hop hunc hfb hspm hspp,
    if hor : swapPred n π σ z.natAbs (z - 1).natAbs || swapPred n π σ z.natAbs (z + 1).natAbs
    then Or.inl (htrue hor) else Or.inr (hfalse (Bool.eq_false_iff.mpr hor)).2⟩
  exact ⟨hε, while1_invariant_aux hπ hε n cs swapped ⟨hj, hop, hunc,
    fun i _ ↦ hfb.last_not_swapped i (by omega),
    fun q₁ q₂ h1 h2 _ _ ↦ hfb.entryAt_lt_iff_init q₁ q₂ h1 h2 (by omega) (by omega)⟩
    hinv fun hsp ↦ (whileFuelPot_step_of_swapPred hε (cycleLast_natAbs_bds hop.isCycleDecomp hj).1
      (cycleLast_natAbs_bds hop.isCycleDecomp hj).2 hsp).2.2.2⟩

/-- Every `alg1IterStates n π j cs` is nonempty. -/
theorem alg1IterStates_ne_nil (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (cs : List (List ℤ)) :
    alg1IterStates n π j cs ≠ [] := by dsimp only [alg1IterStates]; split_ifs <;> simp

/-- The last element of `alg1IterStates n π j cs` is `alg1ForStep n π j cs`. -/
theorem getLast_alg1IterStates (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (cs : List (List ℤ)) :
    (alg1IterStates n π j cs).getLast (alg1IterStates_ne_nil n π j cs) =
      alg1ForStep n π j cs := by
  dsimp only [alg1IterStates, alg1ForStep]; split_ifs
  exacts [List.getLast_append_singleton _, rfl]

/-- The first element of `alg1IterStates n π j cs` is `cs`. -/
theorem head_alg1IterStates (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (cs : List (List ℤ)) :
    (alg1IterStates n π j cs).head (alg1IterStates_ne_nil n π j cs) = cs := by
  dsimp only [alg1IterStates]; split_ifs with hcond
  · rcases n with _ | n'
    · exfalso; simp only [swapPred_eq_true_iff, Bool.or_eq_true] at hcond; omega
    · have hsp := (alg1ChooseEps_props (n := n' + 1) (π := π) (cs := cs)
        (z := cycleLast cs j)).2.1 hcond
      obtain ⟨p, tl, hst⟩ : ∃ p tl, alg1While1Steps (n' + 1) π j
          (alg1ChooseEps (n' + 1) π cs (cycleLast cs j)) (n' + 1) cs = (cs, p) :: tl :=
        ⟨_, _, by rw [alg1While1Steps.eq_def]; dsimp only; rw [ite_t hsp]⟩
      simp [hst]
  · rfl

/-- Every state in `(alg1IterStates n π j cs).dropLast` has `swapPred ... |z| |z + ε| = true`. -/
theorem mem_dropLast_alg1IterStates_swapPred {n : ℕ} {π : SignedPerm (n + 1)} {j : ℕ}
    {cs cs' : List (List ℤ)} (hmem : cs' ∈ (alg1IterStates n π j cs).dropLast) :
    let ε := alg1ChooseEps n π cs (cycleLast cs j)
    swapPred n π (cycleDecompToSignedPerm n cs')
      (cycleLast cs' j).natAbs (cycleLast cs' j + ε).natAbs = true := by
  dsimp only [alg1IterStates] at hmem; split_ifs at hmem; swap; · simp at hmem
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
    List.append_nil] at hmem
  have haux : ∀ fuel c ε, cs' ∈ (alg1While1Steps n π j ε fuel c).map Prod.fst → swapPred n π
      (cycleDecompToSignedPerm n cs') (cycleLast cs' j).natAbs (cycleLast cs' j + ε).natAbs =
      true := fun fuel ↦ by
    induction fuel with
    | zero => simp [alg1While1Steps]
    | succ _ ih =>
      intro c ε hc; rw [alg1While1Steps] at hc; split_ifs at hc with hsp
      · rcases List.mem_cons.mp (List.map_cons ▸ hc) with rfl | hc'; exacts [hsp, ih _ ε hc']
      · simp at hc
  exact haux n cs _ hmem

/-- Termination and invariant preservation for `alg1While1` from a `ForBoundaryInv` state. -/
theorem alg1While1_terminates {n : ℕ} {π : SignedPerm (n + 1)} {j : ℕ}
    {cs : List (List ℤ)} {swapped : Finset ℕ} (hπ : π ∈ cyclicSignedPermsPos n)
    (hj : j < cs.length) (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped)
    (hfb : ForBoundaryInv n j π cs swapped) :
    let ε := alg1ChooseEps n π cs (cycleLast cs j)
    let cs' := alg1While1 n π j ε n cs
    (∃ sw', OrderProperties n π (alg1InitCycles n π) j cs' sw' ∧
      UnchangedOutsideSwapped (alg1InitCycles n π) cs' sw') ∧
    swapPred n π (cycleDecompToSignedPerm n cs')
      (cycleLast cs' j).natAbs (cycleLast cs' j + ε).natAbs = false ∧
    swapPred n π (cycleDecompToSignedPerm n cs')
      (cycleLast cs' j).natAbs (cycleLast cs' j - ε).natAbs = false :=
  let ⟨_, ⟨⟨_, hop', hunc', _, _⟩, hsp_p, hsp_m, _, _⟩⟩ :=
    while1_from_boundary hπ hj hop hunc hfb
  ⟨⟨_, hop', hunc'⟩, hsp_p, hsp_m⟩

private lemma forStep_and_iterStates_of_inv {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {cs₀ : List (List ℤ)} {sw₀ : Finset ℕ}
    (hj_lt : j < cs₀.length) (hop₀ : OrderProperties n π (alg1InitCycles n π) j cs₀ sw₀)
    (hunc₀ : UnchangedOutsideSwapped (alg1InitCycles n π) cs₀ sw₀)
    (hfb₀ : ForBoundaryInv n j π cs₀ sw₀) :
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j); let f := alg1ForStep n π j cs₀
    let sw₁ := sw₀ ∪ alg1ForStepSwapped n π j cs₀
    (ε = -1 ∨ ε = 1) ∧
    (OrderProperties n π (alg1InitCycles n π) (j + 1) f sw₁ ∧
      UnchangedOutsideSwapped (alg1InitCycles n π) f sw₁ ∧ ForBoundaryInv n (j + 1) π f sw₁) ∧
    (∀ c ∈ alg1IterStates n π j cs₀,
      (∃ sw, OrderProperties n π (alg1InitCycles n π) j c sw ∧
        UnchangedOutsideSwapped (alg1InitCycles n π) c sw) ∧
      (swapPred n π (cycleDecompToSignedPerm n c)
        (cycleLast c j).natAbs (cycleLast c j + ε).natAbs = true → SwapProperties n π j c ε)) ∧
    (∀ P : List (List ℤ) → Prop, P cs₀ → (∀ c, WhileStepInv n j π ε c → P c →
        P (alg1While2 n π j n c (cycleLast c j).natAbs (cycleLast c j + ε).natAbs)) →
      ∀ c ∈ alg1IterStates n π j cs₀, P c) := by
  intro ε; dsimp only [alg1ForStep, alg1IterStates, alg1ForStepSwapped]
  set σ₀ := cycleDecompToSignedPerm n cs₀; set z₀ := cycleLast cs₀ j
  by_cases hor : swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs ||
      swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs
  · rw [ite_t hor, ite_t hor, ite_t hor]
    obtain ⟨hε, ⟨_, hop₁, hunc₁, hlast₁, hord₁⟩, hsp_p, hsp_m, h4, h5⟩ :=
      while1_from_boundary hπ hj_lt hop₀ hunc₀ hfb₀
    have hop_succ : OrderProperties n π (alg1InitCycles n π) (j + 1)
        (alg1While1 n π j ε n cs₀) (sw₀ ∪ alg1While1Swapped n π j ε n cs₀) := by
      have hlen : j < (alg1While1 n π j _ n cs₀).length :=
        (hop₁.length_eq.trans hop₀.length_eq.symm) ▸ hj_lt
      dsimp only [ε] at hε ⊢; rcases hε with h | h <;> rw [h] at hsp_p hsp_m hop₁ hlen ⊢
      · exact orderProperties_succ_of_no_swaps hop₁ hlen
          (by simpa [sub_eq_add_neg] using hsp_p) (by simpa [sub_neg_eq_add] using hsp_m)
      · exact orderProperties_succ_of_no_swaps hop₁ hlen hsp_m hsp_p
    refine ⟨hε, ⟨hop_succ, hunc₁, forBoundaryInv_succ_of_parts hop₁ hop_succ hlast₁ hord₁⟩,
      fun c hc ↦ (List.mem_append.mp hc).elim
        (fun h1 ↦ let ⟨sw, hop, hunc, hswp, _⟩ := h4 c h1; ⟨⟨sw, hop, hunc⟩, fun _ ↦ hswp⟩)
        (fun h2 ↦ (List.mem_singleton.mp h2) ▸
          ⟨⟨_, hop₁, hunc₁⟩, fun ht ↦ absurd (hsp_p ▸ ht) Bool.false_ne_true⟩),
      fun P hP hs c hc ↦ (List.mem_append.mp hc).elim ((h5 P hP hs).1 c)
        (fun h ↦ (List.mem_singleton.mp h) ▸ (h5 P hP hs).2)⟩
  · rw [ite_f hor, ite_f hor, ite_f hor, Finset.union_empty]
    obtain ⟨hε, _, hfalse⟩ := alg1ChooseEps_props (n := n) (π := π) (cs := cs₀) (z := z₀)
    obtain ⟨hpm_f, hpp_f⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hor)
    refine ⟨hε, ⟨orderProperties_succ_of_no_swaps hop₀ hj_lt hpm_f hpp_f, hunc₀,
      ⟨fun i hi1 ↦ hfb₀.last_not_swapped i (by omega), hfb₀.desSymmDiff_not_swapped,
        fun q₁ q₂ hq₁ hq₂ _ _ ↦ hfb₀.entryAt_lt_iff_init q₁ q₂ hq₁ hq₂ (by omega) (by omega)⟩⟩,
      fun c hc ↦ (List.mem_singleton.mp hc) ▸ ⟨⟨sw₀, hop₀, hunc₀⟩,
        fun ht ↦ absurd ((hfalse (Bool.eq_false_iff.mpr hor)).1 ▸ ht) Bool.false_ne_true⟩,
      fun P hP _ c hc ↦ (List.mem_singleton.mp hc) ▸ hP⟩

/-- Exact swapped-trace outer `for`-loop invariant for `alg1StartOfFor n π j` (`0 ≤ j ≤ m`). -/
theorem alg1StartOfFor_swapped_invariant {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j ≤ (alg1InitCycles n π).length) :
    OrderProperties n π (alg1InitCycles n π) j (alg1StartOfFor n π j)
      (alg1SwappedBefore n π j) ∧
    UnchangedOutsideSwapped (alg1InitCycles n π) (alg1StartOfFor n π j)
      (alg1SwappedBefore n π j) ∧
    ForBoundaryInv n j π (alg1StartOfFor n π j) (alg1SwappedBefore n π j) := by
  induction j with
  | zero =>
    rw [alg1SwappedBefore_zero]
    exact ⟨orderProperties_alg1InitCycles hπ, unchangedOutsideSwapped_self _,
      forBoundaryInv_alg1InitCycles n π⟩
  | succ j ih =>
    obtain ⟨hop₀, hunc₀, hfb₀⟩ := ih (Nat.le_of_succ_le hj)
    rw [show alg1StartOfFor n π (j + 1) = alg1ForStep n π j (alg1StartOfFor n π j) by
      simp [alg1StartOfFor, List.range_succ, List.foldl_append], alg1SwappedBefore_succ]
    exact (forStep_and_iterStates_of_inv hπ (hop₀.length_eq ▸ hj) hop₀ hunc₀ hfb₀).2.1

/-- Outer `for`-loop invariant for `alg1StartOfFor n π j` (`0 ≤ j ≤ m`). -/
theorem alg1StartOfFor_invariant {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j ≤ (alg1InitCycles n π).length) :
    ∃ swapped, OrderProperties n π (alg1InitCycles n π) j (alg1StartOfFor n π j) swapped ∧
      UnchangedOutsideSwapped (alg1InitCycles n π) (alg1StartOfFor n π j) swapped ∧
      ForBoundaryInv n j π (alg1StartOfFor n π j) swapped :=
  ⟨alg1SwappedBefore n π j, alg1StartOfFor_swapped_invariant hπ hj⟩

/-- `OrderProperties`, `UnchangedOutsideSwapped`, and `SwapProperties` at the start of every
`for`-loop iteration (`\label{thm:order_swap}`). -/
theorem orderProperties_alg1StartOfFor {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j ≤ (alg1InitCycles n π).length) :
    OrderProperties n π (alg1InitCycles n π) j (alg1StartOfFor n π j)
      (alg1SwappedBefore n π j) ∧
    UnchangedOutsideSwapped (alg1InitCycles n π) (alg1StartOfFor n π j)
      (alg1SwappedBefore n π j) ∧
    (j < (alg1InitCycles n π).length →
      let cs₀ := alg1StartOfFor n π j
      let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
      swapPred n π (cycleDecompToSignedPerm n cs₀)
        (cycleLast cs₀ j).natAbs (cycleLast cs₀ j + ε).natAbs = true →
      SwapProperties n π j cs₀ ε) := by
  obtain ⟨hop, hunc, hfb⟩ := alg1StartOfFor_swapped_invariant hπ hj
  refine ⟨hop, hunc, fun hj_lt ↦ ?_⟩
  have hmem : alg1StartOfFor n π j ∈ alg1IterStates n π j (alg1StartOfFor n π j) := by
    have h := List.head_mem (alg1IterStates_ne_nil n π j (alg1StartOfFor n π j))
    rwa [head_alg1IterStates] at h
  exact ((forStep_and_iterStates_of_inv hπ (hop.length_eq ▸ hj_lt) hop hunc hfb).2.2.1 _ hmem).2

/-- Induction over decompositions in `alg1IterStates n π j (alg1StartOfFor n π j)`. -/
theorem alg1IterStates_induction {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j < (alg1InitCycles n π).length)
    (P : List (List ℤ) → Prop) (hbase : P (alg1StartOfFor n π j))
    (hstep : ∀ cs swapped,
      let cs₀ := alg1StartOfFor n π j; let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
      (ε = -1 ∨ ε = 1) → OrderProperties n π (alg1InitCycles n π) j cs swapped →
      UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped → SwapProperties n π j cs ε →
      swapPred n π (cycleDecompToSignedPerm n cs)
        (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true →
      P cs → P (alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) :
    ∀ cs ∈ alg1IterStates n π j (alg1StartOfFor n π j), P cs := by
  obtain ⟨sw₀, hop₀, hunc₀, hfb₀⟩ := alg1StartOfFor_invariant hπ (Nat.le_of_lt hj)
  obtain ⟨hε, _, _, hind⟩ :=
    forStep_and_iterStates_of_inv hπ (hop₀.length_eq ▸ hj) hop₀ hunc₀ hfb₀
  exact hind P hbase fun c ⟨sw, hop, hunc, hswp, hsp⟩ hc ↦ hstep c sw hε hop hunc hswp hsp hc

/-- Order and swap invariant preservation (`\label{thm:order_swap}`): for `j < m` and
`cs ∈ alg1IterStates n π j (alg1StartOfFor n π j)`, `OrderProperties` and
`UnchangedOutsideSwapped` hold, and `swapPred ... = true → SwapProperties n π j cs ε`. -/
theorem orderProperties_and_swapProperties_alg1IterStates {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ alg1IterStates n π j (alg1StartOfFor n π j)) :
    let cs₀ := alg1StartOfFor n π j; let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    (∃ swapped, OrderProperties n π (alg1InitCycles n π) j cs swapped ∧
      UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped) ∧
    (swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true →
      SwapProperties n π j cs ε) := by
  obtain ⟨sw₀, hop₀, hunc₀, hfb₀⟩ := alg1StartOfFor_invariant hπ (Nat.le_of_lt hj)
  exact (forStep_and_iterStates_of_inv hπ (hop₀.length_eq ▸ hj) hop₀ hunc₀ hfb₀).2.2.1 cs hcs

end WhileLoopTerminationAndOrderSwap

section RepairedDescentsPreservedAndCanonical

private lemma isCanonicalCycleDecomp_of_orderProperties {n j : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped) : IsCanonicalCycleDecomp n cs := by
  have hh : ∀ k (hk : k < cs.length), cs[k].getD 0 0 = cycleHead cs k := fun k hk ↦ by
    simp [cycleHead, List.getD_eq_getElem?_getD, hk]
  refine ⟨hop.isCycleDecomp, fun c hc z hz ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hc_eq : cs[i] = cs.getD i [] := by simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    have hr1 : r + 1 < (cs.getD i []).length := by
      simp only [List.length_tail] at hr; rw [← hc_eq]; omega
    rw [hh i hi, show cs[i].tail[r] = entryAt cs (i, r + 1) by
      dsimp only [entryAt]; rw [← hc_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hc_eq ▸ hr1), Option.getD_some, ← List.getElem_tail hr]]
    exact hop.op_relative.2 i hi (r + 1) (by omega) hr1
  · rw [List.pairwise_iff_getElem]; simp only [List.length_map, List.getElem_map]
    exact fun i₁ i₂ _ hi2 h12 ↦
      hh i₁ (lt_trans h12 hi2) ▸ hh i₂ hi2 ▸ hop.op_first.1 i₁ i₂ h12 hi2

/-- In the final `for`-loop iteration `m - 1`, `alg1ForStep` performs no swaps, so
`alg1Cycles n π = alg1StartOfFor n π (m - 1)`. -/
theorem alg1Cycles_eq_alg1StartOfFor_pred {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    let m := (alg1InitCycles n π).length
    alg1Cycles n π = alg1StartOfFor n π (m - 1) ∧ alg1StartOfFor n π m = alg1Cycles n π := by
  set m := (alg1InitCycles n π).length
  rcases eq_or_ne m 0 with hm0 | _
  · rw [show alg1Cycles n π = alg1StartOfFor n π m from rfl, hm0]; exact ⟨rfl, rfl⟩
  · set cs := alg1StartOfFor n π (m - 1)
    obtain ⟨hop, _⟩ := orderProperties_alg1StartOfFor hπ (Nat.sub_le m 1)
    have hsp_f : ∀ δ : ℤ, swapPred n π (cycleDecompToSignedPerm n cs)
        (cycleLast cs (m - 1)).natAbs (cycleLast cs (m - 1) + δ).natAbs = false := fun δ ↦
      Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨_, hbds, hmem⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp h
        rcases hop.op_descents _ hbds.1 hbds.2 hmem with
          ⟨_, _, _, _, _, _, hnl2, _⟩ | ⟨_, _, _, _, _, _, hnl2, _⟩ <;>
          · have := ((mem_allPositions_iff cs _).mp hnl2.1).1; rw [hop.length_eq] at this; omega
    refine ⟨?_, rfl⟩
    rw [show alg1Cycles n π = alg1ForStep n π (m - 1) cs by
      change alg1StartOfFor n π m = _; rw [show m = (m - 1) + 1 by omega]
      simp [alg1StartOfFor, List.range_succ, List.foldl_append, cs]]
    dsimp only [alg1ForStep]; rw [show cycleLast cs (m - 1) - 1 = cycleLast cs (m - 1) + (-1) by
      omega, hsp_f (-1), hsp_f 1]; rfl

/-- Canonical cycle notation (`\label{cor:canonical}`) for `alg1StartOfFor`. -/
theorem isCanonicalCycleDecomp_alg1StartOfFor {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j ≤ (alg1InitCycles n π).length) :
    IsCanonicalCycleDecomp n (alg1StartOfFor n π j) :=
  isCanonicalCycleDecomp_of_orderProperties (orderProperties_alg1StartOfFor hπ hj).1

/-- Canonical cycle notation (`\label{cor:canonical}`) for `alg1IterStates`. -/
theorem isCanonicalCycleDecomp_mem_alg1IterStates {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {j : ℕ} (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ alg1IterStates n π j (alg1StartOfFor n π j)) :
    IsCanonicalCycleDecomp n cs :=
  isCanonicalCycleDecomp_of_orderProperties
    (orderProperties_and_swapProperties_alg1IterStates hπ hj hcs).1.choose_spec.1

/-- Canonical cycle notation (`\label{cor:canonical}`) for `alg1Cycles`. -/
theorem isCanonicalCycleDecomp_alg1Cycles {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) : IsCanonicalCycleDecomp n (alg1Cycles n π) :=
  (alg1Cycles_eq_alg1StartOfFor_pred hπ).2 ▸ isCanonicalCycleDecomp_alg1StartOfFor hπ le_rfl

/-- Repaired `\label{lem:descents_preserved}`:
`descentSet π ∩ Finset.Icc 1 (n - 1) = descentSet (phi n π) ∩ Finset.Icc 1 (n - 1)`. -/
theorem descentSet_phi_inter_Icc {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    descentSet π ∩ Finset.Icc 1 (n - 1) = descentSet (phi n π) ∩ Finset.Icc 1 (n - 1) := by
  obtain ⟨hop, _⟩ := orderProperties_alg1StartOfFor hπ le_rfl
  rw [(alg1Cycles_eq_alg1StartOfFor_pred hπ).2] at hop
  ext d; simp only [Finset.mem_inter, Finset.mem_Icc]
  refine and_congr_left fun hd ↦ ?_; by_contra hne
  rcases hop.op_descents d hd.1 hd.2 ((mem_desSymmDiff_iff π (phi n π) d).mpr (by tauto)) with
    ⟨_, _, _, _, _, _, hnl2, _⟩ | ⟨_, _, _, _, _, _, hnl2, _⟩ <;>
    · have := ((mem_allPositions_iff _ _).mp hnl2.1).1; rw [hop.length_eq] at this; omega

/-- Erratum counterexample for literal `\label{lem:descents_preserved}` on `\label{ex:phi}`. -/
theorem lem_descents_preserved_literal_counterexample :
    let π : SignedPerm 7 := ofOneLine ![2, 5, -6, -1, -3, 7, -4]
    π ∈ cyclicSignedPermsPos 6 ∧ descentSet π ∩ Finset.Icc 1 5 = {2, 4} ∧
    descentSet (phi 6 π) = {0, 2, 4} ∧ descentSet π ∩ Finset.Icc 1 5 ≠ descentSet (phi 6 π) := by
  intro π; have hex := example_ex35_ex39_verified; dsimp only at hex
  have hpi : π ∈ cyclicSignedPermsPos 6 := by
    have h0 : ∀ z : Fin 7, ∃ k : Fin 7, (π.perm ^ k.val) 0 = z := by decide
    rw [mem_cyclicSignedPermsPos_iff, isCyclicSignedPerm_iff]
    refine ⟨(isCyclicPerm_iff_forall_sameCycle (Nat.succ_pos 6) π.perm).mpr fun x y ↦
      let ⟨kx, hkx⟩ := h0 x; let ⟨ky, hky⟩ := h0 y
      (Equiv.Perm.SameCycle.symm ⟨kx.val, hkx⟩).trans ⟨ky.val, hky⟩, by decide⟩
  have h1 : descentSet π ∩ Finset.Icc 1 5 = {2, 4} := by rw [hex.1]; decide
  exact ⟨hpi, h1, hex.2.2.2.2.1, by rw [h1, hex.2.2.2.2.1]; decide⟩

end RepairedDescentsPreservedAndCanonical

section PositionZeroAndDescentsPreserved

private lemma alg1StartOfFor_succ_eq_getLast (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) :
    alg1StartOfFor n π (j + 1) = (alg1IterStates n π j (alg1StartOfFor n π j)).getLast
      (alg1IterStates_ne_nil n π j (alg1StartOfFor n π j)) := by
  rw [getLast_alg1IterStates]; simp [alg1StartOfFor, List.range_succ, List.foldl_append]

private lemma evalSigned_init_one_cases {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    let σ := cycleDecompToSignedPerm n (alg1InitCycles n π)
    evalSigned σ 1 = evalSigned π 1 ∨
      (-1 ≤ evalSigned σ 1 ∧ evalSigned σ 1 < evalSigned π 1) := by
  set cs := alg1InitCycles n π; set σ := cycleDecompToSignedPerm n cs
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  obtain ⟨p₁, hp₁, hp₁_abs⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 le_rfl hn
  have hf := evalSigned_concatWithMax_at_pos hcan.1 hp₁
  rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ, hp₁_abs] at hf
  rcases isLastPos_or_isNonLastPos hp₁ with hl | hnl
  · right; have hop₀ := orderProperties_alg1InitCycles hπ
    have hp1_lt := ((mem_allPositions_iff cs p₁).mp hp₁).1
    have hle_head : entryAt cs p₁ ≤ cycleHead cs p₁.1 :=
      hop₀.op_first.2 _ hp1_lt _ le_rfl _ ((mem_allPositions_iff cs p₁).mp hp₁).2
    have hsig1 : evalSigned σ 1 = cycleHead cs p₁.1 := by
      rw [← hp₁_abs, evalSigned_entryAt_natAbs hcan.1 hp₁, nextAtPos_of_isLastPos hl]
    have hpi_gt : cycleHead cs p₁.1 < evalSigned π 1 := by
      rw [hf.2 hl]; split_ifs with h1'
      · exact hop₀.op_first.1 p₁.1 (p₁.1 + 1) (by omega) h1'
      · have := (entryAt_natAbs_bds hop₀.isCycleDecomp
          (mk_mem_allPositions hp1_lt (cycle_len_pos hop₀.isCycleDecomp hp1_lt))).2
        change (cycleHead cs p₁.1).natAbs ≤ n at this; omega
    exact ⟨by have : (entryAt cs p₁).natAbs = 1 := hp₁_abs; omega, hsig1 ▸ hpi_gt⟩
  · exact Or.inl (hf.1 hnl).symm

private lemma evalSigned_one_lt_neg_one_of_zero_mem {n : ℕ} (hn : 1 ≤ n)
    {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∈ descentSet π) :
    evalSigned π 1 < -1 := by
  have hlt0 := (zero_mem_descentSet_iff (Nat.succ_pos n) π).mp h0
  have hne_m1 : evalSigned π 1 ≠ -1 := fun heq ↦ by
    have hcyc := (isCyclicSignedPerm_iff π).mp ((mem_cyclicSignedPermsPos_iff π).mp hπ).1
    have hsc := (isCyclicPerm_iff_forall_sameCycle (Nat.succ_pos n) π.perm).mp hcyc
      ⟨0, Nat.succ_pos n⟩ ⟨1, by omega⟩
    have hp0 : Function.IsFixedPt π.perm ⟨0, Nat.succ_pos n⟩ := Fin.ext <| Nat.succ.inj <| by
      simpa [SignedPerm.natAbs_signedVal, evalSigned_of_mem le_rfl (Nat.succ_pos n)] using
        congrArg Int.natAbs heq
    exact absurd (congrArg Fin.val (hsc.eq_of_left hp0)) (by dsimp; decide)
  omega

private lemma nodescent0_step {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped) (hsp : swapPred n π
      (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hlt : evalSigned (cycleDecompToSignedPerm n cs) 1 < -1) :
    evalSigned (cycleDecompToSignedPerm n (alg1While2 n π j n cs (cycleLast cs j).natAbs
      (cycleLast cs j + ε).natAbs)) 1 < -1 := by
  dsimp only [alg1While2]
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  set sw := res.2.flatMap fun q ↦ [q.1, q.2]
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  by_cases hmem : 1 ∈ sw
  · obtain ⟨hj, _, _, _, _, _, _, _, _, _, _, hsig_lt, _⟩ :=
      alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
    have hp := isLastPos_last hop.isCycleDecomp hj
    have hev_z : evalSigned σ (cycleLast cs j).natAbs = cycleHead cs j := by
      rw [← entryAt_last hop.isCycleDecomp hj, evalSigned_entryAt_natAbs hop.isCycleDecomp hp.1,
        nextAtPos_of_isLastPos hp]
    have hle_z : cycleLast cs j ≤ cycleHead cs j := entryAt_last hop.isCycleDecomp hj ▸
      hop.op_first.2 j hj j le_rfl _
        (Nat.sub_lt (cycle_len_pos hop.isCycleDecomp hj) Nat.zero_lt_one)
    have hne_z : 1 ≠ (cycleLast cs j).natAbs := fun hz1 ↦ by rw [← hz1] at hev_z; omega
    have hne_ay : 1 ≠ (cycleLast cs j + ε).natAbs := fun hay1 ↦ by
      have := ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).1
      have := (cycleLast_natAbs_bds hop.isCycleDecomp hj).1
      have hz2 : (cycleLast cs j).natAbs = 2 := by omega
      change evalSigned σ (cycleLast cs j).natAbs <
        evalSigned σ (cycleLast cs j + ε).natAbs at hsig_lt
      rw [← hay1, hz2] at hsig_lt; rw [hz2] at hev_z; omega
    exact (evalSigned_res_of_mem_sw_ne hop hsp hmem hne_z hne_ay).symm ▸ hlt
  · by_cases heq : evalSigned σ' 1 = evalSigned σ 1; · rwa [heq]
    obtain ⟨hval, hpair⟩ := step_swap_of_evalSigned_res_ne hop hsp le_rfl hn hmem heq
    change evalSigned σ' 1 = (evalSigned σ 1).sign * ((evalSigned σ' 1).natAbs : ℤ) at hval
    have hne1 : (evalSigned σ' 1).natAbs ≠ 1 := fun h ↦ hmem (h ▸ by
      rcases hpair with hp | hp <;> exact List.mem_flatMap.mpr ⟨_, hp, by simp [σ', res]⟩)
    have := (evalSigned_natAbs_bds σ' le_rfl hn).1
    rw [Int.sign_eq_neg_one_of_neg (by omega)] at hval; omega

/-- Preservation of `0 ∈ Des` (`\label{lem:nodescent0preserved}`) for `alg1StartOfFor`. -/
theorem nodescent0_preserved_alg1StartOfFor {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∈ descentSet π) {j : ℕ}
    (hj : j ≤ (alg1InitCycles n π).length) :
    let σ := cycleDecompToSignedPerm n (alg1StartOfFor n π j)
    evalSigned π 1 < -1 ∧ evalSigned σ 1 < -1 ∧ 0 ∈ descentSet σ := by
  have hpi := evalSigned_one_lt_neg_one_of_zero_mem hn hπ h0
  suffices h : evalSigned (cycleDecompToSignedPerm n (alg1StartOfFor n π j)) 1 < -1 from
    ⟨hpi, h, (zero_mem_descentSet_iff hn _).mpr (by omega)⟩
  induction j with
  | zero =>
    rcases evalSigned_init_one_cases hn hπ with heq | ⟨_, _⟩ <;> [exact heq.symm ▸ hpi; omega]
  | succ j ih =>
    rw [alg1StartOfFor_succ_eq_getLast]
    exact alg1IterStates_induction hπ hj
      (fun cs ↦ evalSigned (cycleDecompToSignedPerm n cs) 1 < -1) (ih (Nat.le_of_lt hj))
      (fun _ _ _ hop _ _ hsp hlt ↦ nodescent0_step hn hop hsp hlt) _
      (List.getLast_mem (alg1IterStates_ne_nil n π j (alg1StartOfFor n π j)))

/-- Preservation of `0 ∈ Des` (`\label{lem:nodescent0preserved}`) for `alg1IterStates`. -/
theorem nodescent0_preserved_alg1IterStates {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∈ descentSet π) {j : ℕ}
    (hj : j < (alg1InitCycles n π).length) {cs : List (List ℤ)}
    (hcs : cs ∈ alg1IterStates n π j (alg1StartOfFor n π j)) :
    let σ := cycleDecompToSignedPerm n cs
    evalSigned π 1 < -1 ∧ evalSigned σ 1 < -1 ∧ 0 ∈ descentSet σ :=
  have hsig : evalSigned (cycleDecompToSignedPerm n cs) 1 < -1 := alg1IterStates_induction hπ hj
    (fun c ↦ evalSigned (cycleDecompToSignedPerm n c) 1 < -1)
    (nodescent0_preserved_alg1StartOfFor hn hπ h0 (Nat.le_of_lt hj)).2.1
    (fun _ _ _ hop _ _ hsp hlt ↦ nodescent0_step hn hop hsp hlt) cs hcs
  ⟨evalSigned_one_lt_neg_one_of_zero_mem hn hπ h0, hsig,
    (zero_mem_descentSet_iff hn _).mpr (by omega)⟩

/-- Negative-descent preservation at `0` for $\phi$ (`\label{cor:nodescent0preserved}`). -/
theorem nodescent0_preserved_phi {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∈ descentSet π) :
    0 ∈ descentSet (phi n π) ∧ evalSigned π 1 < -1 ∧ evalSigned (phi n π) 1 < -1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hlt0 := (zero_mem_descentSet_iff (Nat.succ_pos 0) π).mp h0
    have hnot := ((mem_cyclicSignedPermsPos_iff π).mp hπ).2
    rw [show π.perm⁻¹ (Fin.last 0) = 0 from Fin.ext (by dsimp; omega),
      SignedPerm.isNegative_iff_signedVal_lt_zero] at hnot
    rw [evalSigned_of_mem le_rfl (Nat.succ_pos 0)] at hlt0; exact absurd hlt0 hnot
  · have hres := nodescent0_preserved_alg1StartOfFor (Nat.pos_of_ne_zero hn0) hπ h0 le_rfl
    rw [(alg1Cycles_eq_alg1StartOfFor_pred hπ).2] at hres; exact ⟨hres.2.2, hres.1, hres.2.1⟩

private lemma descent0_iff_neg_one_le {m : ℕ} (hm : 1 ≤ m) (σ : SignedPerm m) :
    (0 ∉ descentSet σ ∨ evalSigned σ 1 = -1) ↔ -1 ≤ evalSigned σ 1 := by
  have := evalSigned_ne_zero σ le_rfl hm
  rw [zero_mem_descentSet_iff hm σ]; omega

private lemma descent0_step {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped) (hε : ε = -1 ∨ ε = 1)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hge : -1 ≤ evalSigned (cycleDecompToSignedPerm n cs) 1) :
    -1 ≤ evalSigned (cycleDecompToSignedPerm n (alg1While2 n π j n cs
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs)) 1 := by
  dsimp only [alg1While2]
  set res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
  set sw := res.2.flatMap fun q ↦ [q.1, q.2]
  set σ := cycleDecompToSignedPerm n cs; set σ' := cycleDecompToSignedPerm n res.1
  by_cases h0 : 1 = (cycleLast cs j).natAbs ∨ 1 = (cycleLast cs j + ε).natAbs
  · rcases h0 with hz1 | hay1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsig_lt, _⟩ :=
        alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
      have hev : evalSigned σ' (cycleLast cs j).natAbs =
          evalSigned σ (cycleLast cs j + ε).natAbs := evalSigned_res_z hop hsp
      change evalSigned σ (cycleLast cs j).natAbs <
        evalSigned σ (cycleLast cs j + ε).natAbs at hsig_lt
      rw [← hz1] at hev hsig_lt; omega
    · have hj := (alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)).1
      have hlen' := length_alg1While2WithPairs n π j n cs
        (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
      have hcd' := isCycleDecomp_alg1While2WithPairs (n := n) (π := π) (j := j) (fuel := n)
        hop.isCycleDecomp (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
      have hz'_eq : cycleLast res.1 j = cycleLast cs j + ε :=
        cycleLast_alg1While2_eq_add_eps hop hε hsp
      have hle_head : cycleLast res.1 j ≤ cycleHead res.1 j :=
        entryAt_last hcd' (hlen' ▸ hj) ▸ (sp_last_and_op_first_of_orderProperties ε hop).2.2 j
          (hlen' ▸ hj) j le_rfl _ (Nat.sub_lt (cycle_len_pos hcd' (hlen' ▸ hj)) Nat.zero_lt_one)
      have hev_zpe : evalSigned σ' (cycleLast cs j + ε).natAbs = cycleHead res.1 j :=
        (evalSigned_res_zpe hop hε hsp).1
      rw [← hay1] at hev_zpe; omega
  · push Not at h0; by_cases hmem : 1 ∈ sw
    · exact (evalSigned_res_of_mem_sw_ne hop hsp hmem h0.1 h0.2 : evalSigned σ' 1 = _).symm ▸ hge
    · by_cases heq : evalSigned σ' 1 = evalSigned σ 1; · rwa [heq]
      obtain ⟨hval, hpair⟩ := step_swap_of_evalSigned_res_ne hop hsp le_rfl hn hmem heq
      have hne := evalSigned_ne_zero σ le_rfl hn
      rcases eq_or_lt_of_le hge with hm1 | hpos1
      · exfalso; apply hmem
        rcases hpair with hp | hp <;> exact List.mem_flatMap.mpr ⟨_, hp, hm1 ▸ by simp⟩
      · change evalSigned σ' 1 = (evalSigned σ 1).sign * ((evalSigned σ' 1).natAbs : ℤ) at hval
        rw [Int.sign_eq_one_of_pos (by omega), one_mul] at hval; omega

/-- Position-$0$ descent dichotomy (`\label{lem:descent0}`) for `alg1StartOfFor`. -/
theorem descent0_alg1StartOfFor {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∉ descentSet π) {j : ℕ}
    (hj : j ≤ (alg1InitCycles n π).length) :
    let σ := cycleDecompToSignedPerm n (alg1StartOfFor n π j)
    0 ∉ descentSet σ ∨ evalSigned σ 1 = -1 := by
  refine (descent0_iff_neg_one_le hn _).mpr ?_; induction j with
  | zero =>
    have := not_lt.mp fun h ↦ h0 ((zero_mem_descentSet_iff (Nat.succ_pos n) π).mpr h)
    have := evalSigned_ne_zero π le_rfl (Nat.succ_pos n)
    rcases evalSigned_init_one_cases hn hπ with heq | h; exacts [heq.symm ▸ (by omega), h.1]
  | succ j ih =>
    rw [alg1StartOfFor_succ_eq_getLast]
    exact alg1IterStates_induction hπ hj
      (fun cs ↦ -1 ≤ evalSigned (cycleDecompToSignedPerm n cs) 1)
      (ih (Nat.le_of_lt hj)) (fun _ _ hε hop _ _ hsp hge ↦ descent0_step hn hop hε hsp hge) _
      (List.getLast_mem (alg1IterStates_ne_nil n π j (alg1StartOfFor n π j)))

/-- Position-$0$ descent dichotomy (`\label{lem:descent0}`) for `alg1IterStates`. -/
theorem descent0_alg1IterStates {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∉ descentSet π) {j : ℕ}
    (hj : j < (alg1InitCycles n π).length) {cs : List (List ℤ)}
    (hcs : cs ∈ alg1IterStates n π j (alg1StartOfFor n π j)) :
    let σ := cycleDecompToSignedPerm n cs
    0 ∉ descentSet σ ∨ evalSigned σ 1 = -1 :=
  (descent0_iff_neg_one_le hn _).mpr <| alg1IterStates_induction hπ hj
    (fun c ↦ -1 ≤ evalSigned (cycleDecompToSignedPerm n c) 1)
    ((descent0_iff_neg_one_le hn _).mp (descent0_alg1StartOfFor hn hπ h0 (Nat.le_of_lt hj)))
    (fun _ _ hε hop _ _ hsp hge ↦ descent0_step hn hop hε hsp hge) cs hcs

/-- Position-$0$ descent dichotomy (`\label{lem:descent0}`) at `phi n π`. -/
theorem descent0_phi {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (h0 : 0 ∉ descentSet π) :
    0 ∉ descentSet (phi n π) ∨ evalSigned (phi n π) 1 = -1 := by
  have h := descent0_alg1StartOfFor hn hπ h0 le_rfl
  rwa [(alg1Cycles_eq_alg1StartOfFor_pred hπ).2] at h

/-- Characterization of $0 \in \mathrm{Des}_\Delta(\pi, \phi(\pi))$ (`\label{cor:descent0}`):
$0 \in \mathrm{Des}_\Delta(\pi, \phi(\pi))$ iff $\pi(1) > 0$ and $\phi(\pi)(1) = -1$. -/
theorem descent0_symmDiff_iff {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    0 ∈ desSymmDiff π (phi n π) ↔ 0 < evalSigned π 1 ∧ evalSigned (phi n π) 1 = -1 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨_, _⟩ ↦ (mem_desSymmDiff_iff π (phi n π) 0).mpr ?_⟩
  · have hmem := (mem_desSymmDiff_iff π (phi n π) 0).mp h0
    have hpi_not : 0 ∉ descentSet π := fun hpi ↦ hmem.mp hpi (nodescent0_preserved_phi hπ hpi).1
    have := not_lt.mp fun h ↦ hpi_not ((zero_mem_descentSet_iff (Nat.succ_pos n) π).mpr h)
    have := evalSigned_ne_zero π le_rfl (Nat.succ_pos n)
    exact ⟨by omega, (descent0_phi hn hπ hpi_not).resolve_left (by tauto)⟩
  · rw [zero_mem_descentSet_iff (Nat.succ_pos n) π, zero_mem_descentSet_iff hn (phi n π)]
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd (by omega) h⟩

private lemma zero_mem_descentSet_negPerm_iff {m : ℕ} (hm : 1 ≤ m) (σ : SignedPerm m) :
    0 ∈ descentSet (negPerm σ) ↔ 0 ∉ descentSet σ := by
  rw [zero_mem_descentSet_iff hm, zero_mem_descentSet_iff hm, evalSigned_negPerm]
  have := evalSigned_ne_zero σ le_rfl hm; omega

/-- Sign-negation symmetry of `Phi` on `cyclicSignedPermsNeg n`: `Phi n π = -Phi n (-π)`. -/
theorem Phi_negPerm {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsNeg n) :
    Phi n π = negPerm (Phi n (negPerm π)) := by
  have hπ' := (negPerm_mem_cyclicSignedPermsPos_iff π).mpr hπ
  rw [Phi_of_mem_neg hπ, Phi_of_mem_pos hπ']
  rcases eq_or_ne n 0 with rfl | hn0
  · exact eq_of_forall_evalSigned fun _ hi1 hi0 ↦ absurd (hi1.trans hi0) (by omega)
  · have hn := Nat.pos_of_ne_zero hn0; set τ := phi n (negPerm π)
    have hiff : 0 ∈ desSymmDiff π (negPerm τ) ↔ 0 ∈ desSymmDiff (negPerm π) τ := by
      have h := zero_mem_descentSet_negPerm_iff (Nat.succ_pos n) (negPerm π)
      rw [negPerm_negPerm] at h
      simp only [mem_desSymmDiff_iff, zero_mem_descentSet_negPerm_iff hn, h]; tauto
    simp only [hiff]; split_ifs <;> rfl

/-- Descent preservation (`\label{thm:descents_preserved}`): for `π ∈ cyclicSignedPerms (n + 1)`,
`descentSet π ∩ Finset.range n = descentSet (Phi n π)`. -/
theorem descentSet_Phi {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPerms (n + 1)) :
    descentSet π ∩ Finset.range n = descentSet (Phi n π) := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hn := Nat.pos_of_ne_zero hn0
  have hpos_case : ∀ {ρ : SignedPerm (n + 1)}, ρ ∈ cyclicSignedPermsPos n →
      descentSet ρ ∩ Finset.range n = descentSet (Phi n ρ) := fun {ρ} hρ ↦ by
    have hicc := Finset.ext_iff.mp (descentSet_phi_inter_Icc hρ)
    rw [Phi_of_mem_pos hρ]; ext i; rcases eq_or_ne i 0 with rfl | hi0
    · split_ifs with h0
      · obtain ⟨_, hm1⟩ := (descent0_symmDiff_iff hn hρ).mp h0
        have hphi0 := (zero_mem_descentSet_iff hn (phi n ρ)).mpr (by omega)
        have hρ0 : 0 ∉ descentSet ρ :=
          fun h ↦ ((mem_desSymmDiff_iff ρ (phi n ρ) 0).mp h0).mp h hphi0
        rw [descentSet_flipOnePerm_mul_of_natAbs_one hn (by rw [hm1]; rfl), ite_t hphi0]
        simp [hn, hρ0]
      · simp only [Finset.mem_inter, Finset.mem_range, hn, and_true]
        have := (mem_desSymmDiff_iff ρ (phi n ρ) 0).not.mp h0; tauto
    · have hi := hicc i; have h1i : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have h_mem : i ∈ descentSet ρ ∧ i < n ↔ i ∈ descentSet (phi n ρ) := by
        by_cases hin : i < n
        · simp only [Finset.mem_inter, Finset.mem_Icc, h1i,
            show i ≤ n - 1 by omega, and_true] at hi; simp [hin, hi]
        · exact ⟨fun h ↦ absurd h.2 hin, fun h ↦ absurd ((mem_descentSet_iff _ _).mp h).1 hin⟩
      simp only [Finset.mem_inter, Finset.mem_range, h_mem]; split_ifs with h0
      · obtain ⟨_, hm1⟩ := (descent0_symmDiff_iff hn hρ).mp h0
        rw [descentSet_flipOnePerm_mul_of_natAbs_one hn (by rw [hm1]; rfl)]
        split_ifs <;> simp [hi0]
      · rfl
  rcases mem_cyclicSignedPermsPos_or_neg hπ with hpos | hneg; · exact hpos_case hpos
  have hπ' := (negPerm_mem_cyclicSignedPermsPos_iff π).mpr hneg
  rw [Phi_negPerm hneg, descentSet_negPerm, ← hpos_case hπ']
  conv_lhs => rw [← negPerm_negPerm π, descentSet_negPerm]
  ext i; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hnot⟩, hin⟩ ↦ ⟨hin, fun ⟨h1, _⟩ ↦ hnot h1⟩,
    fun ⟨hin, hnot⟩ ↦ ⟨⟨by omega, fun h ↦ hnot ⟨h, hin⟩⟩, hin⟩⟩

private lemma filter_lt_zero_alg1While2 (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay : ℕ) :
    ((alg1While2WithPairs n π j fuel cs ax ay).1.flatten.filter (· < 0)).length =
      (cs.flatten.filter (· < 0)).length := by
  rw [fst_alg1While2WithPairs_eq_foldl]
  have hbds := fun {q} (hq : q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2) ↦
    mem_pairs_alg1While2WithPairs_bounds hq
  generalize (alg1While2WithPairs n π j fuel cs ax ay).2 = pairs at hbds ⊢
  induction pairs generalizing cs with
  | nil => rfl
  | cons q _ ih =>
    obtain ⟨hq1, hq2, _⟩ := hbds List.mem_cons_self
    rw [List.foldl_cons, ih (swapEntries cs q.1 q.2) fun hr ↦ hbds (List.mem_cons_of_mem q hr),
      flatten_swapEntries, List.filter_map, List.length_map]
    congr 1; exact List.filter_congr fun w _ ↦ by simp [swapAbsVal_lt_zero_iff hq1.1 hq2.1 w]

private lemma filter_lt_zero_alg1While1 (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (ε : ℤ)
    (fuel : ℕ) (cs : List (List ℤ)) :
    ((alg1While1 n π j ε fuel cs).flatten.filter (· < 0)).length =
      (cs.flatten.filter (· < 0)).length := by
  induction fuel generalizing cs with
  | zero => rfl
  | succ _ ih =>
    rw [alg1While1]; split_ifs; exacts [(ih _).trans (filter_lt_zero_alg1While2 ..), rfl]

/-- Algorithm 1 preserves `negStat`: `negStat (phi n π) = negStat π`. -/
theorem negStat_phi_eq {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsPos n) :
    negStat (phi n π) = negStat π := by
  rw [negStat_eq_negCount, negStat_eq_negCount, phi,
    negCount_cycleDecompToSignedPerm (isCanonicalCycleDecomp_alg1Cycles hπ).1]
  have hfold : ∀ (idxs : List ℕ) (cs : List (List ℤ)),
      ((idxs.foldl (fun c j ↦ alg1ForStep n π j c) cs).flatten.filter (· < 0)).length =
        (cs.flatten.filter (· < 0)).length := fun idxs ↦ by
    induction idxs with
    | nil => exact fun _ ↦ rfl
    | cons _ _ ih =>
      intro cs; rw [List.foldl_cons, ih]; dsimp only [alg1ForStep]; split_ifs
      exacts [filter_lt_zero_alg1While1 n π _ _ n cs, rfl]
  rw [alg1Cycles, hfold, alg1InitCycles, flatten_ltrMaximaSplit,
    ← congrArg SignedPerm.negCount (cycleDecompToSignedPerm_singleCycleWithLastMax hπ),
    negCount_cycleDecompToSignedPerm (isCycleDecomp_singleCycleWithLastMax hπ),
    List.flatten_cons, List.flatten_nil, List.append_nil]
  conv_rhs => rw [singleCycleWithLastMax_eq_dropLast_append hπ]
  rw [List.filter_append, List.length_append]; simp [show ¬ ((n + 1 : ℤ) < 0) by omega]

/-- Applying $\Phi$ preserves `negStat` or decreases it by $1$:
`negStat (Phi n π) = negStat π ∨ negStat (Phi n π) + 1 = negStat π`. -/
theorem negStat_Phi_sub_le {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPerms (n + 1)) :
    negStat (Phi n π) = negStat π ∨ negStat (Phi n π) + 1 = negStat π := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : negStat (Phi 0 π) = 0 := by simp [negStat_eq_negCount]
    rcases mem_cyclicSignedPermsPos_or_neg hπ with hpos | hneg
    · exact Or.inl (by rw [h0, ← negStat_phi_eq hpos]; simp)
    · rw [h0, negStat_eq_negCount, SignedPerm.negCount_def]
      have h1 : (Finset.univ.filter π.IsNegative).card ≤ 1 :=
        (Finset.card_le_univ _).trans (by simp)
      have h2 := Finset.card_pos.mpr ⟨π.perm⁻¹ 0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((mem_cyclicSignedPermsNeg_iff π).mp hneg).2⟩⟩; right; omega
  · have hn := Nat.pos_of_ne_zero hn0
    have hpos_negCount : ∀ {ρ : SignedPerm (n + 1)}, ρ ∈ cyclicSignedPermsPos n →
        negStat (Phi n ρ) =
          if 0 ∈ desSymmDiff ρ (phi n ρ) then negStat ρ - 1 else negStat ρ := fun {ρ} hρ ↦ by
      rw [Phi_of_mem_pos hρ]; split_ifs with h0
      · obtain ⟨_, hm1⟩ := (descent0_symmDiff_iff hn hρ).mp h0
        have habs : ((phi n ρ).signedVal ⟨0, hn⟩).natAbs = 1 := by
          rw [← evalSigned_of_mem le_rfl hn, hm1]; rfl
        rw [SignedPerm.natAbs_signedVal] at habs
        have hperm : (phi n ρ).perm⁻¹ ⟨0, hn⟩ = ⟨0, hn⟩ :=
          Equiv.Perm.inv_eq_iff_eq.mpr (Fin.ext (Nat.succ.inj habs).symm)
        have his_neg : (phi n ρ).IsNegative ((phi n ρ).perm⁻¹ ⟨0, hn⟩) := by
          rw [hperm, SignedPerm.isNegative_iff_signedVal_lt_zero,
            ← evalSigned_of_mem le_rfl hn, hm1]; omega
        rw [negStat_eq_negCount, negCount_flipOnePerm_mul hn (phi n ρ), ite_t his_neg,
          ← negStat_eq_negCount, negStat_phi_eq hρ]
      · exact negStat_phi_eq hρ
    have hone_le_phi : ∀ {ρ : SignedPerm (n + 1)}, ρ ∈ cyclicSignedPermsPos n →
        0 ∈ desSymmDiff ρ (phi n ρ) → 1 ≤ negStat ρ := fun hρ h0 ↦ by
      have := (descent0_symmDiff_iff hn hρ).mp h0; rw [← negStat_phi_eq hρ, negStat_def]
      exact Finset.card_pos.mpr ⟨1, (mem_negativeSet_iff _ 1).mpr ⟨⟨le_rfl, hn⟩, by omega⟩⟩
    rcases mem_cyclicSignedPermsPos_or_neg hπ with hpos | hneg
    · rw [hpos_negCount hpos]; split_ifs with h0
      exacts [Or.inr (Nat.sub_add_cancel (hone_le_phi hpos h0)), Or.inl rfl]
    · have hπ' := (negPerm_mem_cyclicSignedPermsPos_iff π).mpr hneg
      have hneg_pi : 1 ≤ negStat π ∧ negStat π ≤ n + 1 := by
        rw [negStat_eq_negCount, SignedPerm.negCount_def]
        exact ⟨Finset.card_pos.mpr ⟨π.perm⁻¹ (Fin.last n), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ((mem_cyclicSignedPermsNeg_iff π).mp hneg).2⟩⟩,
          (Finset.card_le_univ _).trans (by simp)⟩
      have hstat_neg : ∀ {m : ℕ} (σ : SignedPerm m), negStat (negPerm σ) = m - negStat σ :=
        fun σ ↦ by rw [negStat_eq_negCount, negStat_eq_negCount, negCount_negPerm]
      rw [Phi_negPerm hneg, hstat_neg, hpos_negCount hπ', hstat_neg]; split_ifs with h0
      · have := hstat_neg π ▸ hone_le_phi hπ' h0; left; omega
      · right; omega

end PositionZeroAndDescentsPreserved

end Papers.arxiv_2508_02432
