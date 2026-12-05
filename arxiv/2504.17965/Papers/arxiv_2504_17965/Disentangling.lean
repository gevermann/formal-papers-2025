module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.Registers
import Mathlib.Tactic.Ring

/-!
# Disentangling Quantum Fisher-Yates Algorithms (`A` and `B`)

This module defines the permutation-register initialization schedule (`X_{0 → k}` in parallel) and
the two disentangling Quantum Fisher-Yates algorithms of arXiv:2504.17965:
* **Algorithm 5 (`B`, `disentanglingShuffleSchedule`)**: disentangling quantum Fisher-Yates shuffle
  on `Q(B) = (n + 1) ⌈log₂ n⌉ + m n` qubits (`main.tex:322-337`).
* **Algorithm 3 (`A`, `disentanglingStatePrepSchedule`)**: disentangling state preparation on
  `Q(A) = (n + 1) ⌈log₂ n⌉` qubits (`main.tex:246-260`), realized as the `m = 0` specialization of
  `B`.

## Main definitions

* `permInitSchedule`: parallel `X`-gate layer preparing the identity inverted word `|1⟩_p`.
* `disentanglingShuffleSchedule`: executable `CircuitSchedule (qubitCountB m n)` for Algorithm 5.
* `disentanglingStatePrepSchedule`: executable `CircuitSchedule (qubitCountA n)` for Algorithm 3.

## Main results

* `disentanglingShuffleSchedule_isValid`, `disentanglingStatePrepSchedule_isValid`: parallelism
  validity of `B` and `A`.
* `theorem_disentanglingShuffle_correct` (**Theorem 2**, `theorem:DisentanglingShuffleCorrectness`,
  `main.tex:379-381`, Appendix `main.tex:763-828`): exact action of `B` on arbitrary product data
  states `⨂_{k=0}^{n-1} |ψ_k⟩_{d:k} ⊗ |0⟩_p ⊗ |0⟩_a` (Eq. (4)).
* `corollary_disentanglingStatePrep_correct` (**Corollary 3**,
  `corollary:DisentanglingStateGenerationCorrectness`, `main.tex:384-386`): exact action of `A` as
  the `m = 0` specialization of Theorem 2 (Eq. (2)).
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum

/-! ### Parallel permutation-register initialization `X_{0 → k}` -/

/-- List of qubit wires flipped to initialize the permutation register `H_p` from `|0⟩_p` to the
identity inverted word `⨂_{k=0}^{n-1} |k⟩_{p:k}` (`main.tex:248-250, 324-326`). -/
def permInitWires (N n : ℕ) (h : n * permWidth n ≤ N) : List (Fin N) :=
  (List.finRange (n - 1)).flatMap fun r ↦
    let k : Fin n := ⟨r.val + 1, by omega⟩
    (setBitPositions k.val).attach.map fun ⟨b, hb⟩ ↦
      blockSubregEmb N 0 n (permWidth n) (by omega) k
        ⟨b, lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb) (numBits_le_permWidth k.isLt)⟩

/-- Parallel `X`-gate schedule initializing `H_p` from `|0⟩_p` to `permKet n 1`. -/
def permInitSchedule (N n : ℕ) (h : n * permWidth n ≤ N) : CircuitSchedule N :=
  CircuitSchedule.par ((permInitWires N n h).map fun q ↦ CircuitSchedule.single (.x q))

theorem permInitWires_nodup (N n : ℕ) (h : n * permWidth n ≤ N) :
    (permInitWires N n h).Nodup := by
  rw [permInitWires, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro r _
    refine List.Nodup.map ?_ (List.nodup_attach.mpr (setBitPositions_pairwise_lt _).nodup)
    intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hval : b₁ = b₂ := by
      have := congrArg Fin.val heq
      simp only [blockSubregEmb_apply] at this
      omega
    exact Subtype.ext hval
  · refine (List.nodup_finRange (n - 1)).imp ?_
    intro r₁ r₂ hr q hq₁ hq₂
    obtain ⟨⟨b₁, _⟩, _, rfl⟩ := List.mem_map.mp hq₁
    obtain ⟨⟨b₂, _⟩, _, heq⟩ := List.mem_map.mp hq₂
    have hne : (⟨r₁.val + 1, by omega⟩ : Fin n) ≠ ⟨r₂.val + 1, by omega⟩ := by
      intro h'; apply hr; exact Fin.ext (by have := congrArg Fin.val h'; simp at this; omega)
    exact blockSubregEmb_ne (by omega) hne _ _ heq.symm

theorem permInitSchedule_isValid (N n : ℕ) (h : n * permWidth n ≤ N) :
    (permInitSchedule N n h).IsValid := by
  rw [permInitSchedule, CircuitSchedule.isValid_par_iff]
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    exact CircuitSchedule.isValid_single _
  · rw [List.pairwise_map]
    refine (permInitWires_nodup N n h).imp ?_
    intro a b hab
    simpa [Finset.disjoint_singleton] using hab

theorem permInitWires_length (N n : ℕ) (h : n * permWidth n ≤ N) :
    (permInitWires N n h).length = ∑ k ∈ Finset.Ico 1 n, hammingWeight k := by
  rw [permInitWires, List.length_flatMap]
  have hmap :
      ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
        ((setBitPositions (r.val + 1)).attach.map fun ⟨b, hb⟩ ↦
          blockSubregEmb N 0 n (permWidth n) (by omega) ⟨r.val + 1, by omega⟩
            ⟨b, lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb)
              (numBits_le_permWidth (by omega))⟩).length) =
      (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦ hammingWeight (r.val + 1) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp [length_setBitPositions]
  rw [hmap, ← Fin.sum_univ_def]
  let e : Fin (n - 1) ≃ {k // k ∈ Finset.Ico 1 n} :=
    { toFun := fun r ↦ ⟨r.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      invFun := fun k ↦ ⟨k.val - 1, by
        have := (Finset.mem_Ico.mp k.2).1; have := (Finset.mem_Ico.mp k.2).2; omega⟩
      left_inv := fun r ↦ Fin.ext (Nat.add_sub_cancel r.val 1)
      right_inv := fun k ↦ Subtype.ext (by have := (Finset.mem_Ico.mp k.2).1; dsimp; omega) }
  rw [← Finset.sum_attach (Finset.Ico 1 n)]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Gate count of `permInitSchedule`: `∑_{k=1}^{n-1} Δ(k) * G(X)` (`main.tex:477`). -/
theorem permInitSchedule_gateCount (gc : GateCosts) (N n : ℕ) (h : n * permWidth n ≤ N) :
    (permInitSchedule N n h).gateCount gc =
      ∑ k ∈ Finset.Ico 1 n, hammingWeight k * gc.x := by
  rw [permInitSchedule, CircuitSchedule.gateCount_par, List.map_map]
  simp only [Function.comp_def, CircuitSchedule.gateCount_single, PrimitiveOp.cost_x,
    List.map_const', List.sum_replicate, smul_eq_mul, permInitWires_length, Finset.sum_mul]

/-- Cycle count of `permInitSchedule`: `C(X)` for `n ≥ 2` and `0` for `n ≤ 1` (`main.tex:530`). -/
theorem permInitSchedule_cycleCount (gc : GateCosts) (N n : ℕ) (h : n * permWidth n ≤ N) :
    (permInitSchedule N n h).cycleCount gc = if 2 ≤ n then gc.x else 0 := by
  have hfold : ∀ (l : List (Fin N)),
      (l.map fun q ↦ CircuitSchedule.single (.x q)).foldr
        (fun s acc ↦ max (s.cycleCount gc) acc) 0 = if l = [] then 0 else gc.x := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons, CircuitSchedule.cycleCount_single,
        PrimitiveOp.cost_x, List.cons_ne_nil, ↓reduceIte]
      rw [ih]
      split_ifs <;> simp
  rw [permInitSchedule, CircuitSchedule.cycleCount_par, hfold]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    have hne : permInitWires N n h ≠ [] := by
      intro hnil
      have hlen := permInitWires_length N n h
      rw [hnil, List.length_nil] at hlen
      have h1 : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
      have hpos : 1 ≤ ∑ k ∈ Finset.Ico 1 n, hammingWeight k :=
        le_trans (hammingWeight_pos le_rfl)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1)
      omega
    rw [ite_eq_right hne]
  · rw [ite_eq_right hn]
    have hnil : permInitWires N n h = [] := by
      have : n - 1 = 0 := by omega
      simp [permInitWires, this]
    rw [ite_eq_left hnil]

/-- Evaluating a list of `X` gates on distinct wires flips exactly the wires in the list. -/
private theorem eval_xList_ket {N : ℕ} (l : List (Fin N)) (hnodup : l.Nodup) (x : Fin N → Bool) :
    Circuit.eval (l.flatMap fun q ↦ [PrimitiveOp.toPlacedGate (.x q)]) (ket x) =
      ket (fun q ↦ if q ∈ l then !(x q) else x q) := by
  induction l generalizing x with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
    rw [List.flatMap_cons, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      PrimitiveOp.toPlacedGate_x, eval_placedNot_ket, ih hrest_nd]
    congr 1
    funext q
    by_cases hqa : q = a
    · subst hqa; simp [ha_not]
    · simp [hqa]

/-- `permInitSchedule` maps `|0⟩_p ⊗ |rest⟩` to `|1⟩_p ⊗ |rest⟩` (`main.tex:766`). -/
theorem eval_permInitSchedule_ket {n R : ℕ} (rest : Fin R → Bool) :
    (permInitSchedule (n * permWidth n + R) n (by omega)).toCircuit.eval
        (ket (Fin.append (fun _ ↦ false) rest)) =
      ket (Fin.append (permStateBits n 1) rest) := by
  rw [permInitSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
  have hflat :
      (permInitWires (n * permWidth n + R) n (by omega)).flatMap
        (fun a ↦ (CircuitSchedule.single (.x a)).toCircuit) =
      (permInitWires (n * permWidth n + R) n (by omega)).flatMap
        fun q ↦ [PrimitiveOp.toPlacedGate (.x q)] :=
    List.flatMap_congr fun q _ ↦ CircuitSchedule.toCircuit_single (.x q)
  rw [hflat, eval_xList_ket _ (permInitWires_nodup _ _ _)]
  congr 1
  funext q
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · rw [Fin.append_left, Fin.append_left]
    set k := (finProdFinEquiv.symm i).1
    set b := (finProdFinEquiv.symm i).2
    have hi_eq : i = finProdFinEquiv (k, b) := (finProdFinEquiv.apply_symm_apply i).symm
    have hmem :
        Fin.castAdd R i ∈ permInitWires (n * permWidth n + R) n (by omega) ↔
          k.val.testBit b.val = true := by
      simp only [permInitWires, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨r, b', hb', heq⟩
        have hval := congrArg Fin.val heq
        have hival : i.val = k.val * permWidth n + b.val := by
          rw [hi_eq]; simp [finProdFinEquiv]; ring
        simp only [Fin.val_castAdd, blockSubregEmb_apply, Nat.zero_add] at hval
        have hw : 0 < permWidth n := lt_of_le_of_lt (Nat.zero_le _) b.isLt
        have hdiv : i.val / permWidth n = k.val := by
          rw [hival, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt b.isLt, add_zero]
        have hmod : i.val % permWidth n = b.val := by
          rw [hival, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hb'_lt : b' < permWidth n :=
          lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb') (numBits_le_permWidth (by omega))
        have hdiv2 : i.val / permWidth n = r.val + 1 := by
          rw [← hval, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hb'_lt, add_zero]
        have hmod2 : i.val % permWidth n = b' := by
          rw [← hval, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb'_lt]
        have hk : k.val = r.val + 1 := hdiv.symm.trans hdiv2
        have hb_eq : b.val = b' := hmod.symm.trans hmod2
        rw [hk, hb_eq]
        exact mem_setBitPositions.mp hb'
      · intro htb
        have hk_pos : 1 ≤ k.val := by
          by_contra h0
          have hk0 : k.val = 0 := by omega
          rw [hk0] at htb
          simp at htb
        refine ⟨⟨k.val - 1, by omega⟩, b.val, ?_, ?_⟩
        · have hsub : k.val - 1 + 1 = k.val := by omega
          rw [hsub]
          exact mem_setBitPositions.mpr htb
        · apply Fin.ext
          have hival : i.val = k.val * permWidth n + b.val := by
            rw [hi_eq]; simp [finProdFinEquiv]; ring
          have hsub : k.val - 1 + 1 = k.val := by omega
          simp [blockSubregEmb_apply, hival, hsub]
    have hperm : permStateBits n 1 i = k.val.testBit b.val := by
      rw [hi_eq, permStateBits_apply]
      simp [natToBits_testBit]
    rw [hperm]
    by_cases ht : k.val.testBit b.val = true
    · rw [ite_eq_left (hmem.mpr ht), ht]; rfl
    · have hf : k.val.testBit b.val = false := Bool.eq_false_iff.mpr ht
      rw [ite_eq_right (fun hm ↦ ht (hmem.mp hm)), hf]
  · rw [Fin.append_right, Fin.append_right]
    have hnot : Fin.natAdd (n * permWidth n) j ∉
        permInitWires (n * permWidth n + R) n (by omega) := by
      simp only [permInitWires, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_attach, Subtype.exists]
      rintro ⟨r, b, hb, heq⟩
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd, blockSubregEmb_apply, Nat.zero_add] at hval
      have hb_lt : b < permWidth n :=
        lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb) (numBits_le_permWidth (by omega))
      have hmul : (r.val + 1 + 1) * permWidth n ≤ n * permWidth n :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    rw [ite_eq_right hnot]

/-- Evaluation of `permInitSchedule` on a 3-register state `|0⟩_p ⊗ |a⟩_a ⊗ |d⟩_d`. -/
theorem eval_permInitSchedule_3reg {n A D : ℕ} (a : Fin A → Bool) (d : Fin D → Bool) :
    (permInitSchedule ((n * permWidth n + A) + D) n (by omega)).toCircuit.eval
        (ket (Fin.append (Fin.append (fun _ ↦ false) a) d)) =
      ket (Fin.append (Fin.append (permStateBits n 1) a) d) := by
  have hcast_assoc :
      ∀ (p : Fin (n * permWidth n) → Bool) (q : Fin ((n * permWidth n + A) + D)),
        Fin.append (Fin.append p a) d q =
          Fin.append p (Fin.append a d) (finCongr (Nat.add_assoc (n * permWidth n) A D) q) := by
    intro p q
    refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
    · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
      · have h1 : finCongr (Nat.add_assoc (n * permWidth n) A D)
            (Fin.castAdd D (Fin.castAdd A qp)) = Fin.castAdd (A + D) qp := Fin.ext rfl
        rw [h1, Fin.append_left, Fin.append_left, Fin.append_left]
      · have h1 : finCongr (Nat.add_assoc (n * permWidth n) A D)
            (Fin.castAdd D (Fin.natAdd (n * permWidth n) qa)) =
            Fin.natAdd (n * permWidth n) (Fin.castAdd D qa) := Fin.ext rfl
        rw [h1, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · have h1 : finCongr (Nat.add_assoc (n * permWidth n) A D)
          (Fin.natAdd (n * permWidth n + A) qd) =
          Fin.natAdd (n * permWidth n) (Fin.natAdd A qd) := Fin.ext (by simp [Nat.add_assoc])
      rw [h1, Fin.append_right, Fin.append_right, Fin.append_right]
  have hinit' := eval_permInitSchedule_ket (n := n) (R := A + D) (Fin.append a d)
  rw [permInitSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
  have hflat :
      (permInitWires ((n * permWidth n + A) + D) n (by omega)).flatMap
        (fun q ↦ (CircuitSchedule.single (.x q)).toCircuit) =
      (permInitWires ((n * permWidth n + A) + D) n (by omega)).flatMap
        fun q ↦ [PrimitiveOp.toPlacedGate (.x q)] :=
    List.flatMap_congr fun q _ ↦ CircuitSchedule.toCircuit_single (.x q)
  rw [hflat, eval_xList_ket _ (permInitWires_nodup _ _ _)]
  congr 1
  funext q
  have hmem_iff :
      q ∈ permInitWires ((n * permWidth n + A) + D) n (by omega) ↔
        finCongr (Nat.add_assoc (n * permWidth n) A D) q ∈
          permInitWires (n * permWidth n + (A + D)) n (by omega) := by
    simp only [permInitWires, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨r, bb, hbb, heq⟩
      exact ⟨r, bb, hbb, Fin.ext (by
        have := congrArg Fin.val heq; simpa [blockSubregEmb_apply] using this)⟩
    · rintro ⟨r, bb, hbb, heq⟩
      exact ⟨r, bb, hbb, Fin.ext (by
        have := congrArg Fin.val heq; simpa [blockSubregEmb_apply] using this)⟩
  have hinit_eq :
      (fun x ↦ if x ∈ permInitWires (n * permWidth n + (A + D)) n (by omega)
        then !(Fin.append (fun _ : Fin (n * permWidth n) ↦ false) (Fin.append a d) x)
        else Fin.append (fun _ : Fin (n * permWidth n) ↦ false) (Fin.append a d) x) =
      Fin.append (permStateBits n 1) (Fin.append a d) := by
    have hflat' :
        (permInitSchedule (n * permWidth n + (A + D)) n (by omega)).toCircuit.eval
          (ket (Fin.append (fun _ : Fin (n * permWidth n) ↦ false) (Fin.append a d))) =
        ket (fun x ↦ if x ∈ permInitWires (n * permWidth n + (A + D)) n (by omega)
          then !(Fin.append (fun _ : Fin (n * permWidth n) ↦ false) (Fin.append a d) x)
          else Fin.append (fun _ : Fin (n * permWidth n) ↦ false) (Fin.append a d) x) := by
      rw [permInitSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
      have hf :
          (permInitWires (n * permWidth n + (A + D)) n (by omega)).flatMap
            (fun x ↦ (CircuitSchedule.single (.x x)).toCircuit) =
          (permInitWires (n * permWidth n + (A + D)) n (by omega)).flatMap
            fun x ↦ [PrimitiveOp.toPlacedGate (.x x)] :=
        List.flatMap_congr fun x _ ↦ CircuitSchedule.toCircuit_single (.x x)
      rw [hf, eval_xList_ket _ (permInitWires_nodup _ _ _)]
    have hket_eq := hflat'.symm.trans hinit'
    by_contra hne
    have h1 : (ket (Fin.append (permStateBits n 1) (Fin.append a d))).ofLp
        (Fin.append (permStateBits n 1) (Fin.append a d)) = 1 := by simp [ket]
    rw [← hket_eq] at h1
    simp [ket, Ne.symm hne] at h1
  have hq := congrFun hinit_eq (finCongr (Nat.add_assoc (n * permWidth n) A D) q)
  rw [hcast_assoc (permStateBits n 1) q, ← hq, hcast_assoc (fun _ ↦ false) q]
  by_cases hm : q ∈ permInitWires ((n * permWidth n + A) + D) n (by omega)
  · rw [ite_eq_left hm, ite_eq_left (hmem_iff.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hmem_iff.mpr hm)]

/-! ### Reusable 3-register bitstring composition, swap, and glue lemmas -/

/-- Reading a permutation subregister `k` out of `Fin.append (Fin.append (blocksToBits p) a) d`. -/
theorem append3_comp_perm {n A D : ℕ} (p : Fin n → Fin (permWidth n) → Bool)
    (a : Fin A → Bool) (d : Fin D → Bool) (k : Fin n) :
    Fin.append (Fin.append (blocksToBits p) a) d ∘
      blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) k = p k := by
  funext r
  simp only [Function.comp_apply]
  have h1 :
      blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) k r =
        Fin.castAdd D (Fin.castAdd A (finProdFinEquiv (k, r))) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [h1, Fin.append_left, Fin.append_left, blocksToBits_apply]

/-- Reading a sub-slice of the ancilla register out of `Fin.append (Fin.append p a) d`. -/
theorem append3_comp_anc {P A D off w : ℕ} (h : off + w ≤ A)
    (p : Fin P → Bool) (a : Fin A → Bool) (d : Fin D → Bool) :
    Fin.append (Fin.append p a) d ∘ subregEmb ((P + A) + D) (P + off) w (by omega) =
      a ∘ subregEmb A off w h := by
  funext r
  simp only [Function.comp_apply]
  have h1 :
      subregEmb ((P + A) + D) (P + off) w (by omega) r =
        Fin.castAdd D (Fin.natAdd P (subregEmb A off w h r)) := by
    apply Fin.ext
    simp [Nat.add_assoc]
  rw [h1, Fin.append_left, Fin.append_right]

/-- Reading a data subregister `k` out of `Fin.append (Fin.append p a) (blocksToBits d)`. -/
theorem append3_comp_data {P A n m : ℕ} (p : Fin P → Bool) (a : Fin A → Bool)
    (d : Fin n → Fin m → Bool) (k : Fin n) :
    Fin.append (Fin.append p a) (blocksToBits d) ∘
      blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) k = d k := by
  funext r
  simp only [Function.comp_apply]
  have h1 :
      blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) k r =
        Fin.natAdd (P + A) (finProdFinEquiv (k, r)) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [h1, Fin.append_right, blocksToBits_apply]

/-- Gluing a bitstring onto a sub-slice of the middle ancilla register in a 3-register append. -/
theorem glue_append3_anc {P A D off w : ℕ} (h : off + w ≤ A) (z : Fin w → Bool)
    (p : Fin P → Bool) (a : Fin A → Bool) (d : Fin D → Bool) :
    glue (subregEmb ((P + A) + D) (P + off) w (by omega)) z (Fin.append (Fin.append p a) d) =
      Fin.append (Fin.append p (glue (subregEmb A off w h) z a)) d := by
  funext q
  refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
  · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
    · rw [Fin.append_left, Fin.append_left, glue_of_not]
      · rw [Fin.append_left, Fin.append_left]
      · intro r hr
        have := congrArg Fin.val hr
        simp only [subregEmb_apply, Fin.val_castAdd] at this
        omega
    · rw [Fin.append_left, Fin.append_right]
      by_cases hqa : ∃ r : Fin w, subregEmb A off w h r = qa
      · obtain ⟨r, rfl⟩ := hqa
        have hq' :
            Fin.castAdd D (Fin.natAdd P (subregEmb A off w h r)) =
              subregEmb ((P + A) + D) (P + off) w (by omega) r := by
          apply Fin.ext; simp [Nat.add_assoc]
        rw [hq', glue_apply_emb, glue_apply_emb]
      · rw [glue_of_not _ _ _ (by
          intro r hr
          apply hqa
          refine ⟨r, Fin.ext ?_⟩
          have := congrArg Fin.val hr
          simp only [subregEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this ⊢
          omega),
          glue_of_not _ _ _ (fun r hr ↦ hqa ⟨r, hr⟩)]
        rw [Fin.append_left, Fin.append_right]
  · rw [Fin.append_right, glue_of_not]
    · rw [Fin.append_right]
    · intro r hr
      have := congrArg Fin.val hr
      simp only [subregEmb_apply, Fin.val_natAdd] at this
      omega

/-- Swapping two permutation subregisters `j ≠ i` inside a 3-register append permutes `p` by
`Equiv.swap j i`. -/
theorem swapSubregBits_append3_perm {n A D : ℕ} {j i : Fin n} (hji : j ≠ i)
    (p : Fin n → Fin (permWidth n) → Bool) (a : Fin A → Bool) (d : Fin D → Bool) :
    swapSubregBits
        (blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) j)
        (blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) i)
        (Fin.append (Fin.append (blocksToBits p) a) d) =
      Fin.append (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap j i k))) a) d := by
  let ej := blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) j
  let ei := blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) i
  have hdisj : ∀ r₁ r₂, ej r₁ ≠ ei r₂ := blockSubregEmb_ne (by omega) hji
  funext q
  refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
  · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
    · set k := (finProdFinEquiv.symm qp).1
      set r := (finProdFinEquiv.symm qp).2
      have hqp : qp = finProdFinEquiv (k, r) := (finProdFinEquiv.apply_symm_apply qp).symm
      have hemb : ∀ u : Fin n,
          Fin.castAdd D (Fin.castAdd A (finProdFinEquiv (u, r))) =
            blockSubregEmb ((n * permWidth n + A) + D) 0 n (permWidth n) (by omega) u r := by
        intro u; apply Fin.ext; simp [finProdFinEquiv]; ring
      rw [hqp, Fin.append_left, Fin.append_left, blocksToBits_apply]
      by_cases hkj : k = j
      · subst hkj
        rw [hemb k, swapSubregBits_apply_left, Equiv.swap_apply_left]
        exact congrFun (append3_comp_perm p a d i) r
      · by_cases hki : k = i
        · subst hki
          rw [hemb k, swapSubregBits_apply_right hdisj, Equiv.swap_apply_right]
          exact congrFun (append3_comp_perm p a d j) r
        · rw [hemb k, swapSubregBits_apply_other _
            (fun s h ↦ blockSubregEmb_ne (by omega) (Ne.symm hkj) s r h)
            (fun s h ↦ blockSubregEmb_ne (by omega) (Ne.symm hki) s r h),
            Equiv.swap_apply_of_ne_of_ne hkj hki]
          exact congrFun (append3_comp_perm p a d k) r
    · rw [Fin.append_left, Fin.append_right, swapSubregBits_apply_other]
      · rw [Fin.append_left, Fin.append_right]
      · intro r hr
        have hval := congrArg Fin.val hr
        simp only [blockSubregEmb_apply, Nat.zero_add, Fin.val_castAdd, Fin.val_natAdd] at hval
        have hmul : (j.val + 1) * permWidth n ≤ n * permWidth n :=
          Nat.mul_le_mul_right _ j.isLt
        rw [Nat.add_mul, one_mul] at hmul
        omega
      · intro r hr
        have hval := congrArg Fin.val hr
        simp only [blockSubregEmb_apply, Nat.zero_add, Fin.val_castAdd, Fin.val_natAdd] at hval
        have hmul : (i.val + 1) * permWidth n ≤ n * permWidth n :=
          Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, one_mul] at hmul
        omega
  · rw [Fin.append_right, swapSubregBits_apply_other]
    · rw [Fin.append_right]
    · intro r hr
      have hval := congrArg Fin.val hr
      simp only [blockSubregEmb_apply, Nat.zero_add, Fin.val_natAdd] at hval
      have hmul : (j.val + 1) * permWidth n ≤ n * permWidth n :=
        Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · intro r hr
      have hval := congrArg Fin.val hr
      simp only [blockSubregEmb_apply, Nat.zero_add, Fin.val_natAdd] at hval
      have hmul : (i.val + 1) * permWidth n ≤ n * permWidth n :=
        Nat.mul_le_mul_right _ i.isLt
      rw [Nat.add_mul, one_mul] at hmul
      omega

/-- Swapping two data subregisters `j ≠ i` inside a 3-register append permutes `d` by
`Equiv.swap j i`. -/
theorem swapSubregBits_append3_data {P A n m : ℕ} {j i : Fin n} (hji : j ≠ i)
    (p : Fin P → Bool) (a : Fin A → Bool) (d : Fin n → Fin m → Bool) :
    swapSubregBits
        (blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) j)
        (blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) i)
        (Fin.append (Fin.append p a) (blocksToBits d)) =
      Fin.append (Fin.append p a) (blocksToBits (fun k ↦ d (Equiv.swap j i k))) := by
  let ej := blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) j
  let ei := blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) i
  have hdisj : ∀ r₁ r₂, ej r₁ ≠ ei r₂ := blockSubregEmb_ne (by omega) hji
  funext q
  refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
  · rw [Fin.append_left, swapSubregBits_apply_other]
    · rw [Fin.append_left]
    · intro r hr
      have hval := congrArg Fin.val hr
      simp only [blockSubregEmb_apply, Fin.val_castAdd] at hval
      omega
    · intro r hr
      have hval := congrArg Fin.val hr
      simp only [blockSubregEmb_apply, Fin.val_castAdd] at hval
      omega
  · set k := (finProdFinEquiv.symm qd).1
    set r := (finProdFinEquiv.symm qd).2
    have hqd : qd = finProdFinEquiv (k, r) := (finProdFinEquiv.apply_symm_apply qd).symm
    have hemb : ∀ u : Fin n,
        Fin.natAdd (P + A) (finProdFinEquiv (u, r)) =
          blockSubregEmb ((P + A) + n * m) (P + A) n m (by omega) u r := by
      intro u; apply Fin.ext; simp [finProdFinEquiv]; ring
    rw [hqd, Fin.append_right, blocksToBits_apply]
    by_cases hkj : k = j
    · subst hkj
      rw [hemb k, swapSubregBits_apply_left, Equiv.swap_apply_left]
      exact congrFun (append3_comp_data p a d i) r
    · by_cases hki : k = i
      · subst hki
        rw [hemb k, swapSubregBits_apply_right hdisj, Equiv.swap_apply_right]
        exact congrFun (append3_comp_data p a d j) r
      · rw [hemb k, swapSubregBits_apply_other _
          (fun s h ↦ blockSubregEmb_ne (by omega) (Ne.symm hkj) s r h)
          (fun s h ↦ blockSubregEmb_ne (by omega) (Ne.symm hki) s r h),
          Equiv.swap_apply_of_ne_of_ne hkj hki]
        exact congrFun (append3_comp_data p a d k) r

/-! ### Disentangling Shuffle `B` (Algorithm 5) & State Preparation `A` (Algorithm 3) -/

/-- Embedding of the low `|i|_bin` qubits of `H_a` inside the `qubitCountB m n`-qubit register. -/
def disentAncLowEmb (m n i : ℕ) (hin : i < n) :
    Fin (numBits i) ↪ Fin (qubitCountB m n) :=
  subregEmb (qubitCountB m n) (n * permWidth n) (numBits i) (by
    have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
    rw [qubitCountB_eq, qubitCountA_eq]
    omega)

/-- Embedding of permutation subregister `H_{p : k}` inside the `qubitCountB m n`-qubit register. -/
def disentPermEmb (m n : ℕ) (k : Fin n) :
    Fin (permWidth n) ↪ Fin (qubitCountB m n) :=
  blockSubregEmb (qubitCountB m n) 0 n (permWidth n) (by
    rw [qubitCountB_eq, qubitCountA_eq]; omega) k

/-- Embedding of the low `|i|_bin` qubits of permutation subregister `H_{p : k}`. -/
def disentPermLowEmb (m n i : ℕ) (hin : i < n) (k : Fin n) :
    Fin (numBits i) ↪ Fin (qubitCountB m n) :=
  subregEmb (qubitCountB m n) (k.val * permWidth n) (numBits i) (by
    have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
    have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n :=
      Nat.mul_le_mul_right _ k.isLt
    rw [Nat.add_mul, one_mul] at hmul
    rw [qubitCountB_eq, qubitCountA_eq]
    omega)

/-- Embedding of data subregister `H_{d : k}` inside the `qubitCountB m n`-qubit register. -/
def disentDataEmb (m n : ℕ) (k : Fin n) :
    Fin m ↪ Fin (qubitCountB m n) :=
  blockSubregEmb (qubitCountB m n) (qubitCountA n) n m (by
    rw [qubitCountB_eq]) k

private theorem disentAncLow_ne_perm (m n i : ℕ) (hin : i < n) (k : Fin n)
    (r : Fin (numBits i)) (s : Fin (permWidth n)) :
    disentAncLowEmb m n i hin r ≠ disentPermEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [disentAncLowEmb, disentPermEmb, subregEmb_apply, blockSubregEmb_apply,
    Nat.zero_add] at hval
  have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem disentAncLow_ne_data (m n i : ℕ) (hin : i < n) (k : Fin n)
    (r : Fin (numBits i)) (s : Fin m) :
    disentAncLowEmb m n i hin r ≠ disentDataEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [disentAncLowEmb, disentDataEmb, subregEmb_apply, blockSubregEmb_apply] at hval
  rw [qubitCountA_eq] at hval
  have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
  omega

private theorem disentPermLow_ne_anc (m n i : ℕ) (hin : i < n) (k : Fin n)
    (r : Fin (numBits i)) (s : Fin (permWidth n)) :
    disentPermLowEmb m n i hin k r ≠
      subregEmb (qubitCountB m n) (n * permWidth n) (permWidth n) (by
        rw [qubitCountB_eq, qubitCountA_eq]; omega) s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [disentPermLowEmb, subregEmb_apply] at hval
  have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
  have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem disentPermEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (a b : Fin (permWidth n)) :
    disentPermEmb m n k₁ a ≠ disentPermEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountB_eq, qubitCountA_eq]; omega) hne a b

private theorem disentDataEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (a b : Fin m) :
    disentDataEmb m n k₁ a ≠ disentDataEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountB_eq]) hne a b

/-- Controlled swap loop `for j = 0 .. i - 1` of iteration `i` in `B` (`main.tex:329-332`). -/
def disentSwapLoop (m n i : ℕ) (hin : i < n) : CircuitSchedule (qubitCountB m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun j ↦
      let jf : Fin n := ⟨j.val, lt_trans j.isLt hin⟩
      let ifin : Fin n := ⟨i, hin⟩
      have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt j.isLt)
      let pat := natToBits (numBits i) j.val
      let dSwap :=
        multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
          (disentDataEmb m n jf) (disentDataEmb m n ifin)
          (disentAncLow_ne_data m n i hin jf) (disentAncLow_ne_data m n i hin ifin)
          (disentDataEmb_ne m n hne)
      let pSwap :=
        multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
          (disentPermEmb m n jf) (disentPermEmb m n ifin)
          (disentAncLow_ne_perm m n i hin jf) (disentAncLow_ne_perm m n i hin ifin)
          (disentPermEmb_ne m n hne)
      .seq dSwap pSwap)

/-- Target ancilla wires for `X_{j → 0}` (the `Δ(j)` set bit positions of `j` in `H_a`). -/
def disentUncompTargets (m n i j : ℕ) (hji : j ≤ i) (hin : i < n) :
    List (Fin (qubitCountB m n)) :=
  (setBitPositions j).attach.map fun ⟨b, hb⟩ ↦
    subregEmb (qubitCountB m n) (n * permWidth n) (permWidth n) (by
      rw [qubitCountB_eq, qubitCountA_eq]; omega)
      ⟨b, lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb)
        (le_trans (numBits_mono hji) (numBits_le_permWidth hin))⟩

private theorem disentPermLow_ne_uncompTarget (m n i j : ℕ) (hji : j ≤ i) (hin : i < n)
    (k : Fin n) {t : Fin (qubitCountB m n)} (ht : t ∈ disentUncompTargets m n i j hji hin)
    (s : Fin (numBits i)) :
    disentPermLowEmb m n i hin k s ≠ t := by
  rw [disentUncompTargets] at ht
  obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp ht
  exact disentPermLow_ne_anc m n i hin k s _

/-- Ancilla uncomputation loop `for j = 1 .. i` of iteration `i` in `B` (`main.tex:333-335`). -/
def disentUncompLoop (m n i : ℕ) (hin : i < n) : CircuitSchedule (qubitCountB m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun r ↦
      let jVal := r.val + 1
      let jf : Fin n := ⟨jVal, by omega⟩
      multiCtrlBitFlipSchedule (disentPermLowEmb m n i hin jf) (natToBits (numBits i) i)
        (disentUncompTargets m n i jVal (by omega) hin)
        (fun _ ht s ↦ disentPermLow_ne_uncompTarget m n i jVal (by omega) hin jf ht s))

/-- Single iteration `i` (`1 ≤ i < n`) of the disentangling shuffle `B` (`main.tex:327-336`). -/
noncomputable def disentanglingShuffleIter (m n i : ℕ) (hin : i < n) :
    CircuitSchedule (qubitCountB m n) :=
  .seq ((shuklaVedulaSchedule i).mapWires (disentAncLowEmb m n i hin))
    (.seq (disentSwapLoop m n i hin) (disentUncompLoop m n i hin))

/-- **Algorithm 5 (`B`, `main.tex:322-337`)**: Disentangling Quantum Fisher-Yates shuffle on
`qubitCountB m n = (n + 1) ⌈log₂ n⌉ + m n` qubits. -/
noncomputable def disentanglingShuffleSchedule (m n : ℕ) : CircuitSchedule (qubitCountB m n) :=
  .seq (permInitSchedule (qubitCountB m n) n (by rw [qubitCountB_eq, qubitCountA_eq]; omega))
    (CircuitSchedule.ofList
      ((List.finRange (n - 1)).map fun r ↦
        disentanglingShuffleIter m n (r.val + 1) (by omega)))

/-- **Algorithm 3 (`A`, `main.tex:246-260`)**: Disentangling Quantum Fisher-Yates state preparation
on `qubitCountA n = (n + 1) ⌈log₂ n⌉` qubits (`m = 0` special case of Algorithm 5). -/
noncomputable def disentanglingStatePrepSchedule (n : ℕ) : CircuitSchedule (qubitCountA n) :=
  disentanglingShuffleSchedule 0 n

/-- `disentanglingShuffleSchedule m n` is a valid parallel schedule. -/
theorem disentanglingShuffleSchedule_isValid (m n : ℕ) :
    (disentanglingShuffleSchedule m n).IsValid := by
  rw [disentanglingShuffleSchedule, CircuitSchedule.isValid_seq_iff]
  refine ⟨permInitSchedule_isValid _ _ _, CircuitSchedule.isValid_ofList fun s hs ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  rw [disentanglingShuffleIter, CircuitSchedule.isValid_seq_iff, CircuitSchedule.isValid_seq_iff]
  refine ⟨CircuitSchedule.isValid_mapWires _ (shuklaVedulaSchedule_isValid _), ?_, ?_⟩
  · refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    rw [CircuitSchedule.isValid_seq_iff]
    exact ⟨multiCtrlSubregSwapSchedule_isValid .., multiCtrlSubregSwapSchedule_isValid ..⟩
  · refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact multiCtrlBitFlipSchedule_isValid ..

/-- `disentanglingStatePrepSchedule n` is a valid parallel schedule. -/
theorem disentanglingStatePrepSchedule_isValid (n : ℕ) :
    (disentanglingStatePrepSchedule n).IsValid :=
  disentanglingShuffleSchedule_isValid 0 n

/-! ### Correctness of `B` (Theorem 2) and `A` (Corollary 3) -/

private theorem glue_natToBits_zero {w c j : ℕ} (hcw : c ≤ w) (hj : j < 2 ^ c) :
    glue (subregEmb w 0 c (by omega)) (natToBits c j) (fun _ ↦ false) = natToBits w j := by
  funext b
  by_cases hbc : b.val < c
  · have hb : b = subregEmb w 0 c (by omega) ⟨b.val, hbc⟩ := by apply Fin.ext; simp
    conv_lhs => rw [hb]
    rw [glue_apply_emb]
    rfl
  · rw [glue_of_not]
    · exact (testBit_eq_false_of_lt_pow hj (by omega)).symm
    · intro r hr
      have := congrArg Fin.val hr
      simp only [subregEmb_apply, Nat.zero_add] at this
      have := r.isLt
      omega

private theorem eval_disentSwapLoop {m n i : ℕ} (hin : i < n)
    (p : Fin n → Fin (permWidth n) → Bool) (j : Fin (i + 1)) (d : Fin n → Fin m → Bool) :
    (disentSwapLoop m n i hin).toCircuit.eval
        (ket (Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
          (blocksToBits d))) =
      ket (Fin.append
        (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))
          (natToBits (permWidth n) j.val))
        (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))) := by
  rw [disentSwapLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hanc_eq : ∀ (p' : Fin n → Fin (permWidth n) → Bool) (d' : Fin n → Fin m → Bool),
      Fin.append (Fin.append (blocksToBits p') (natToBits (permWidth n) j.val))
          (blocksToBits d') ∘ disentAncLowEmb m n i hin =
        natToBits (numBits i) j.val := by
    intro p' d'
    have h1 := append3_comp_anc (P := n * permWidth n) (A := permWidth n) (D := n * m)
      (off := 0) (w := numBits i) (by have := numBits_le_permWidth hin; omega)
      (blocksToBits p') (natToBits (permWidth n) j.val) (blocksToBits d')
    funext r
    have hr := congrFun h1 r
    simpa only [disentAncLowEmb, Function.comp_apply, subregEmb_apply, Nat.add_zero, Nat.zero_add,
      natToBits_testBit] using hr
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun j' : Fin t ↦
        let jf : Fin n := ⟨j'.val, by omega⟩
        let ifin : Fin n := ⟨i, hin⟩
        have hne : jf ≠ ifin := fun h ↦ by
          have := congrArg Fin.val h; simp [jf, ifin] at this; have := j'.isLt; omega
        let pat := natToBits (numBits i) j'.val
        let dSwap :=
          multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
            (disentDataEmb m n jf) (disentDataEmb m n ifin)
            (disentAncLow_ne_data m n i hin jf) (disentAncLow_ne_data m n i hin ifin)
            (disentDataEmb_ne m n hne)
        let pSwap :=
          multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
            (disentPermEmb m n jf) (disentPermEmb m n ifin)
            (disentAncLow_ne_perm m n i hin jf) (disentAncLow_ne_perm m n i hin ifin)
            (disentPermEmb_ne m n hne)
        (CircuitSchedule.seq dSwap pSwap).toCircuit)
        (ket (Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
          (blocksToBits d))) =
      if j.val < t then
        ket (Fin.append
          (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))
            (natToBits (permWidth n) j.val))
          (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))))
      else
        ket (Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
          (blocksToBits d)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun j' : Fin (t + 1) ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ by
              have := congrArg Fin.val h; simp [jf, ifin] at this; have := j'.isLt; omega
            let pat := natToBits (numBits i) j'.val
            let dSwap :=
              multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
                (disentDataEmb m n jf) (disentDataEmb m n ifin)
                (disentAncLow_ne_data m n i hin jf) (disentAncLow_ne_data m n i hin ifin)
                (blockSubregEmb_ne (by rw [qubitCountB_eq]) hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
                (disentPermEmb m n jf) (disentPermEmb m n ifin)
                (disentAncLow_ne_perm m n i hin jf) (disentAncLow_ne_perm m n i hin ifin)
                (blockSubregEmb_ne (by rw [qubitCountB_eq, qubitCountA_eq]; omega) hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) =
          (List.finRange t).flatMap (fun j' : Fin t ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ by
              have := congrArg Fin.val h; simp [jf, ifin] at this; have := j'.isLt; omega
            let pat := natToBits (numBits i) j'.val
            let dSwap :=
              multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
                (disentDataEmb m n jf) (disentDataEmb m n ifin)
                (disentAncLow_ne_data m n i hin jf) (disentAncLow_ne_data m n i hin ifin)
                (disentDataEmb_ne m n hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule (disentAncLowEmb m n i hin) pat
                (disentPermEmb m n jf) (disentPermEmb m n ifin)
                (disentAncLow_ne_perm m n i hin jf) (disentAncLow_ne_perm m n i hin ifin)
                (disentPermEmb_ne m n hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [CircuitSchedule.toCircuit_seq, Circuit.eval_append, Fin.val_last]
      have hpat_iff : natToBits (numBits i) j.val = natToBits (numBits i) t ↔ j.val = t :=
        ⟨fun h ↦ natToBits_inj (lt_two_pow_numBits_of_le (Nat.le_of_lt_succ j.isLt))
            (lt_two_pow_numBits_of_le (by omega)) h,
          fun h ↦ congrArg (natToBits (numBits i)) h⟩
      by_cases hjt : j.val < t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.lt_succ_of_lt hjt)]
        have hne_jt : j.val ≠ t := Nat.ne_of_lt hjt
        rw [eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
          ite_eq_right (mt hpat_iff.mp hne_jt),
          eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
          ite_eq_right (mt hpat_iff.mp hne_jt)]
      · rw [ite_eq_right hjt]
        by_cases hjeq : j.val = t
        · rw [ite_eq_left (by omega)]
          have hjeq_fin : (⟨t, by omega⟩ : Fin n) = j.castLE hin := Fin.ext hjeq.symm
          have hne_ti : (⟨t, by omega⟩ : Fin n) ≠ ⟨i, hin⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hswap_d :
              swapSubregBits (disentDataEmb m n ⟨t, by omega⟩) (disentDataEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
                    (blocksToBits d)) =
                Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_data (P := n * permWidth n) (A := permWidth n) hne_ti _ _ _
          have hswap_p :
              swapSubregBits (disentPermEmb m n ⟨t, by omega⟩) (disentPermEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) (natToBits (permWidth n) j.val))
                    (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k)))) =
                Fin.append
                  (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k)))
                    (natToBits (permWidth n) j.val))
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_perm (A := permWidth n) (D := n * m) hne_ti _ _ _
          rw [eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
            ite_eq_left (hpat_iff.mpr hjeq), hswap_d,
            eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
            ite_eq_left (hpat_iff.mpr hjeq), hswap_p]
          simp only [hjeq_fin]
        · rw [ite_eq_right (by omega)]
          rw [eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
            ite_eq_right (mt hpat_iff.mp hjeq),
            eval_multiCtrlSubregSwapSchedule_ket, hanc_eq,
            ite_eq_right (mt hpat_iff.mp hjeq)]
  have hmain := hprefix i (le_refl i)
  rw [hmain]
  by_cases hji : j.val < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    have hjeq : j.castLE hin = ⟨i, hin⟩ := Fin.ext (by have := j.isLt; simp; omega)
    simp [hjeq]

private theorem disentUncompTargets_nodup (m n i j : ℕ) (hji : j ≤ i) (hin : i < n) :
    (disentUncompTargets m n i j hji hin).Nodup := by
  rw [disentUncompTargets]
  refine List.Nodup.map ?_ (List.nodup_attach.mpr (setBitPositions_pairwise_lt j).nodup)
  intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
  dsimp only at heq
  have hfin := (subregEmb (qubitCountB m n) (n * permWidth n) (permWidth n) (by
    rw [qubitCountB_eq, qubitCountA_eq]; omega)).injective heq
  exact Subtype.ext (congrArg Fin.val hfin)

private theorem eval_disentUncompLoop {m n i : ℕ} (hin : i < n)
    (σ : Equiv.Perm (Fin i)) (j : Fin (i + 1)) (d : Fin (n * m) → Bool) :
    let σ' := extendPermPrefix hin (recursivePermEquiv i (j, σ))
    (disentUncompLoop m n i hin).toCircuit.eval
        (ket (Fin.append (Fin.append (permStateBits n σ') (natToBits (permWidth n) j.val)) d)) =
      ket (Fin.append (Fin.append (permStateBits n σ') (fun _ ↦ false)) d) := by
  intro σ'
  rw [disentUncompLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hperm_low : ∀ (k : Fin n) (a : Fin (permWidth n) → Bool),
      Fin.append (Fin.append (permStateBits n σ') a) d ∘ disentPermLowEmb m n i hin k =
        natToBits (numBits i) (σ'⁻¹ k).val := by
    intro k a
    funext r
    have hr_lt : r.val < permWidth n := lt_of_lt_of_le r.isLt (numBits_le_permWidth hin)
    have heq : disentPermLowEmb m n i hin k r =
        blockSubregEmb (qubitCountB m n) 0 n (permWidth n)
          (by rw [qubitCountB_eq, qubitCountA_eq]; omega) k ⟨r.val, hr_lt⟩ := by
      apply Fin.ext; simp [disentPermLowEmb, subregEmb_apply]
    simp only [Function.comp_apply, heq]
    have hcomp := congrFun (append3_comp_perm (A := permWidth n) (D := n * m)
      (fun u ↦ natToBits (permWidth n) (σ'⁻¹ u).val) a d k) ⟨r.val, hr_lt⟩
    simpa only [permStateBits_eq_blocksToBits, Function.comp_apply, natToBits_testBit] using hcomp
  have hmatch_iff : ∀ (r : ℕ) (hr : r < i),
      natToBits (numBits i) (σ'⁻¹ ⟨r + 1, by omega⟩).val = natToBits (numBits i) i ↔
        r + 1 = j.val := by
    intro r hr
    have hle_i : (σ'⁻¹ ⟨r + 1, by omega⟩).val ≤ i := by
      rw [extendPermPrefix_inv_of_lt hin _ _ (show (⟨r + 1, by omega⟩ : Fin n).val < i + 1 by
        dsimp; omega)]
      simp only [Fin.val_castLE]
      exact Nat.le_of_lt_succ (Fin.isLt _)
    have hval_i : σ'⁻¹ (j.castLE hin) = ⟨i, hin⟩ := by
      simp only [σ']
      rw [extendPermPrefix_inv_of_lt hin _ _ j.isLt]
      have h1 : (⟨(j.castLE hin).val, j.isLt⟩ : Fin (i + 1)) = j := Fin.ext rfl
      rw [h1, recursivePermEquiv_eq_map, recursivePermMap_inv_apply_eq]
      rfl
    constructor
    · intro hbits
      have heq_val : (σ'⁻¹ ⟨r + 1, by omega⟩).val = i :=
        natToBits_inj (lt_two_pow_numBits_of_le hle_i) (lt_two_pow_numBits_of_le le_rfl) hbits
      have hfin : σ'⁻¹ ⟨r + 1, by omega⟩ = σ'⁻¹ (j.castLE hin) := by
        rw [hval_i]; exact Fin.ext heq_val
      exact congrArg Fin.val (σ'⁻¹.injective hfin)
    · intro heq
      have hfin : (⟨r + 1, by omega⟩ : Fin n) = j.castLE hin := Fin.ext heq
      rw [hfin, hval_i]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (multiCtrlBitFlipSchedule (disentPermLowEmb m n i hin ⟨r.val + 1, by omega⟩)
          (natToBits (numBits i) i)
          (disentUncompTargets m n i (r.val + 1) (by omega) hin)
          (fun _ hu s ↦
            disentPermLow_ne_uncompTarget m n i (r.val + 1) (by omega) hin _ hu s)).toCircuit)
        (ket (Fin.append (Fin.append (permStateBits n σ') (natToBits (permWidth n) j.val)) d)) =
      ket (Fin.append
        (Fin.append (permStateBits n σ')
          (if j.val ≤ t then (fun _ ↦ false) else natToBits (permWidth n) j.val)) d) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, Nat.le_zero]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, hj0, natToBits_zero]
      · rw [ite_eq_right hj0]
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (multiCtrlBitFlipSchedule (disentPermLowEmb m n i hin ⟨r.val + 1, by omega⟩)
              (natToBits (numBits i) i)
              (disentUncompTargets m n i (r.val + 1) (by omega) hin)
              (fun _ hu s ↦
                disentPermLow_ne_uncompTarget m n i (r.val + 1) (by omega) hin _ hu s)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (multiCtrlBitFlipSchedule (disentPermLowEmb m n i hin ⟨r.val + 1, by omega⟩)
              (natToBits (numBits i) i)
              (disentUncompTargets m n i (r.val + 1) (by omega) hin)
              (fun _ hu s ↦ disentPermLow_ne_uncompTarget m n i (r.val + 1)
                (by omega) hin _ hu s)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Fin.val_last]
      rw [eval_multiCtrlBitFlipSchedule_ket _ _ _ _
            (disentUncompTargets_nodup m n i (t + 1) (by omega) hin),
          hperm_low]
      by_cases hjt : j.val ≤ t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.le_succ_of_le hjt)]
        have hne : t + 1 ≠ j.val := by omega
        rw [ite_eq_right (mt (hmatch_iff t (by omega)).mp hne)]
      · rw [ite_eq_right hjt]
        by_cases hjeq : t + 1 = j.val
        · rw [ite_eq_left ((hmatch_iff t (by omega)).mpr hjeq),
            ite_eq_left (show j.val ≤ t + 1 by omega)]
          congr 1
          funext q
          refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
          · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
            · have hnot : Fin.castAdd (n * m) (Fin.castAdd (permWidth n) qp) ∉
                  disentUncompTargets m n i (t + 1) (by omega) hin := by
                simp only [disentUncompTargets, List.mem_map, List.mem_attach, Subtype.exists,
                  true_and]
                rintro ⟨b, _, heq⟩
                have := congrArg Fin.val heq
                simp only [subregEmb_apply, Fin.val_castAdd] at this
                omega
              rw [ite_eq_right hnot, Fin.append_left, Fin.append_left, Fin.append_left,
                Fin.append_left]
            · rw [Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]
              have hmem :
                  Fin.castAdd (n * m) (Fin.natAdd (n * permWidth n) qa) ∈
                    disentUncompTargets m n i (t + 1) (by omega) hin ↔
                    j.val.testBit qa.val = true := by
                simp only [disentUncompTargets, List.mem_map, List.mem_attach, Subtype.exists,
                  true_and]
                constructor
                · rintro ⟨b, hb, heq⟩
                  have hval := congrArg Fin.val heq
                  simp only [subregEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
                  have hbq : b = qa.val := by omega
                  rw [← hjeq, ← hbq]
                  exact mem_setBitPositions.mp hb
                · intro htb
                  rw [← hjeq] at htb
                  refine ⟨qa.val, mem_setBitPositions.mpr htb, ?_⟩
                  apply Fin.ext; simp
              by_cases htb : j.val.testBit qa.val = true
              · rw [ite_eq_left (hmem.mpr htb)]
                simp [natToBits_testBit, htb]
              · have hf : j.val.testBit qa.val = false := Bool.eq_false_iff.mpr htb
                rw [ite_eq_right (fun hm ↦ htb (hmem.mp hm))]
                simp [natToBits_testBit, hf]
          · have hnot : Fin.natAdd (qubitCountA n) qd ∉
                disentUncompTargets m n i (t + 1) (by omega) hin := by
              simp only [disentUncompTargets, List.mem_map, List.mem_attach, Subtype.exists,
                true_and]
              rintro ⟨b, hb, heq⟩
              have hb_lt : b < permWidth n :=
                lt_of_lt_of_le (lt_numBits_of_mem_setBitPositions hb)
                  (le_trans (numBits_mono (by omega)) (numBits_le_permWidth hin))
              have hval := congrArg Fin.val heq
              simp only [subregEmb_apply, Fin.val_natAdd] at hval
              rw [qubitCountA_eq] at hval
              omega
            rw [ite_eq_right hnot, Fin.append_right, Fin.append_right]
        · rw [ite_eq_right (mt (hmatch_iff t (by omega)).mp hjeq),
            ite_eq_right (show ¬ j.val ≤ t + 1 by omega)]
  have hmain := hprefix i (le_refl i)
  rw [hmain, ite_eq_left (Nat.le_of_lt_succ j.isLt)]

/-- Single-iteration step on a computational basis state `|ξ_i(σ, b)⟩` (`main.tex:772-826`). -/
private theorem eval_disentanglingShuffleIter_sum {m n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (b : Fin n → Fin m → Bool) :
    (disentanglingShuffleIter m n i hin).toCircuit.eval
        ((((Real.sqrt (i.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ σ : Equiv.Perm (Fin i),
            ket (Fin.append
              (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
              (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))) =
      (((Real.sqrt ((i + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ' : Equiv.Perm (Fin (i + 1)),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix hin σ')) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix hin σ')⁻¹ k)))) := by
  simp only [disentanglingShuffleIter, CircuitSchedule.toCircuit_seq, Circuit.eval_append,
    map_smul, map_sum]
  have hstep_term : ∀ σ : Equiv.Perm (Fin i),
      (disentUncompLoop m n i hin).toCircuit.eval
        ((disentSwapLoop m n i hin).toCircuit.eval
          (((shuklaVedulaSchedule i).mapWires (disentAncLowEmb m n i hin)).toCircuit.eval
            (ket (Fin.append
              (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
              (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))))) =
      (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (i + 1),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix hin (recursivePermEquiv i (j, σ))))
              (fun _ ↦ false))
            (blocksToBits (fun k ↦
              b ((extendPermPrefix hin (recursivePermEquiv i (j, σ)))⁻¹ k)))) := by
    intro σ
    rw [CircuitSchedule.toCircuit_mapWires]
    have hanc0 :
        Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))) ∘
          disentAncLowEmb m n i hin = fun _ ↦ false := by
      have h1 := append3_comp_anc (P := n * permWidth n) (A := permWidth n) (D := n * m)
        (off := 0) (w := numBits i) (by have := numBits_le_permWidth hin; omega)
        (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false)
        (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))
      funext r; exact congrFun h1 r
    have hU :
        ((shuklaVedulaSchedule i).toCircuit.mapWires (disentAncLowEmb m n i hin)).eval
          (ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))) =
        (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin (i + 1),
            ket (Fin.append
              (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ))
                (natToBits (permWidth n) j.val))
              (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))) := by
      rw [eval_mapWires_ket_smul_sum (disentAncLowEmb m n i hin) (shuklaVedulaSchedule i).toCircuit
        _ _ _ (by rw [hanc0]; exact shuklaVedula_correct hi)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hg := glue_append3_anc (P := n * permWidth n) (A := permWidth n) (D := n * m)
        (off := 0) (w := numBits i) (by have := numBits_le_permWidth hin; omega)
        (natToBits (numBits i) j.val)
        (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false)
        (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))
      rw [glue_natToBits_zero (numBits_le_permWidth hin)
        (lt_two_pow_numBits_of_le (Nat.le_of_lt_succ j.isLt))] at hg
      exact hg
    rw [hU, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permStateBits_eq_blocksToBits, eval_disentSwapLoop hin]
    have hperm_eq :
        blocksToBits (fun k ↦
          natToBits (permWidth n)
            ((extendPermPrefix (le_of_lt hin) σ)⁻¹ (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)).val) =
        permStateBits n (extendPermPrefix hin (recursivePermEquiv i (j, σ))) := by
      rw [permStateBits_eq_blocksToBits]
      congr 1
      funext k
      rw [recursivePermEquiv_eq_map, extendPermPrefix_recursive_inv hin j σ k]
    have hdata_eq :
        blocksToBits (fun k ↦
          b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) =
        blocksToBits (fun k ↦ b ((extendPermPrefix hin (recursivePermEquiv i (j, σ)))⁻¹ k)) := by
      congr 1
      funext k
      rw [recursivePermEquiv_eq_map, extendPermPrefix_recursive_inv hin j σ k]
    rw [hperm_eq, hdata_eq]
    exact eval_disentUncompLoop hin σ j _
  simp_rw [hstep_term, ← Finset.smul_sum, smul_smul]
  have hcoeff :
      (((Real.sqrt (i.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt ((i + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hcoeff]
  congr 1
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (recursivePermEquiv i) _ _ fun _ ↦ rfl

/-- Computational-basis correctness of `disentanglingShuffleSchedule m n` (`n ≥ 1`). -/
private theorem disentanglingShuffle_eval_basis {m n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → Fin m → Bool) :
    (disentanglingShuffleSchedule m n).toCircuit.eval
        (ket (Fin.append (Fin.append (fun _ ↦ false) (fun _ ↦ false)) (blocksToBits b))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ket (Fin.append (Fin.append (permStateBits n σ) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
  rw [disentanglingShuffleSchedule, CircuitSchedule.toCircuit_seq, Circuit.eval_append,
    CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hinit :
      (permInitSchedule (qubitCountB m n) n
          (by rw [qubitCountB_eq, qubitCountA_eq]; omega)).toCircuit.eval
          (ket (Fin.append (Fin.append (fun _ ↦ false) (fun _ ↦ false)) (blocksToBits b))) =
        ket (Fin.append (Fin.append (permStateBits n 1) (fun _ ↦ false)) (blocksToBits b)) := by
    have hcast_assoc :
        ∀ {P A D : ℕ} (p : Fin P → Bool) (a : Fin A → Bool) (d : Fin D → Bool)
          (q : Fin ((P + A) + D)),
          Fin.append (Fin.append p a) d q =
            Fin.append p (Fin.append a d) (finCongr (Nat.add_assoc P A D) q) := by
      intro P A D p a d q
      refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
      · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
        · have h1 : finCongr (Nat.add_assoc P A D) (Fin.castAdd D (Fin.castAdd A qp)) =
              Fin.castAdd (A + D) qp := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_left, Fin.append_left]
        · have h1 : finCongr (Nat.add_assoc P A D) (Fin.castAdd D (Fin.natAdd P qa)) =
              Fin.natAdd P (Fin.castAdd D qa) := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
      · have h1 : finCongr (Nat.add_assoc P A D) (Fin.natAdd (P + A) qd) =
            Fin.natAdd P (Fin.natAdd A qd) := Fin.ext (by simp [Nat.add_assoc])
        rw [h1, Fin.append_right, Fin.append_right, Fin.append_right]
    have hinit' := eval_permInitSchedule_ket (n := n) (R := permWidth n + n * m)
      (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b))
    rw [permInitSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
    have hflat :
        (permInitWires (qubitCountB m n) n
          (by rw [qubitCountB_eq, qubitCountA_eq]; omega)).flatMap
          (fun a ↦ (CircuitSchedule.single (.x a)).toCircuit) =
        (permInitWires (qubitCountB m n) n
          (by rw [qubitCountB_eq, qubitCountA_eq]; omega)).flatMap
          fun q ↦ [PrimitiveOp.toPlacedGate (.x q)] :=
      List.flatMap_congr fun q _ ↦ CircuitSchedule.toCircuit_single (.x q)
    rw [hflat, eval_xList_ket _ (permInitWires_nodup _ _ _)]
    congr 1
    funext q
    have hmem_iff :
        q ∈ permInitWires (qubitCountB m n) n (by rw [qubitCountB_eq, qubitCountA_eq]; omega) ↔
          finCongr (Nat.add_assoc (n * permWidth n) (permWidth n) (n * m)) q ∈
            permInitWires (n * permWidth n + (permWidth n + n * m)) n (by omega) := by
      simp only [permInitWires, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨r, bb, hbb, heq⟩
        exact ⟨r, bb, hbb, Fin.ext (by
          have := congrArg Fin.val heq
          simpa [blockSubregEmb_apply] using this)⟩
      · rintro ⟨r, bb, hbb, heq⟩
        exact ⟨r, bb, hbb, Fin.ext (by
          have := congrArg Fin.val heq
          simpa [blockSubregEmb_apply] using this)⟩
    have hinit_eq :
        (fun x ↦ if x ∈ permInitWires (n * permWidth n + (permWidth n + n * m)) n (by omega)
          then !(Fin.append (fun _ : Fin (n * permWidth n) ↦ false)
            (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)) x)
          else Fin.append (fun _ : Fin (n * permWidth n) ↦ false)
            (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)) x) =
        Fin.append (permStateBits n 1)
          (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)) := by
      have hflat' :
          (permInitSchedule (n * permWidth n + (permWidth n + n * m)) n (by omega)).toCircuit.eval
            (ket (Fin.append (fun _ : Fin (n * permWidth n) ↦ false)
              (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)))) =
          ket (fun x ↦ if x ∈ permInitWires (n * permWidth n + (permWidth n + n * m)) n (by omega)
            then !(Fin.append (fun _ : Fin (n * permWidth n) ↦ false)
              (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)) x)
            else Fin.append (fun _ : Fin (n * permWidth n) ↦ false)
              (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)) x) := by
        rw [permInitSchedule, CircuitSchedule.toCircuit_par, List.flatMap_map]
        have hf :
            (permInitWires (n * permWidth n + (permWidth n + n * m)) n (by omega)).flatMap
              (fun x ↦ (CircuitSchedule.single (.x x)).toCircuit) =
            (permInitWires (n * permWidth n + (permWidth n + n * m)) n (by omega)).flatMap
              fun x ↦ [PrimitiveOp.toPlacedGate (.x x)] :=
          List.flatMap_congr fun x _ ↦ CircuitSchedule.toCircuit_single (.x x)
        rw [hf, eval_xList_ket _ (permInitWires_nodup _ _ _)]
      have hket_eq := hflat'.symm.trans hinit'
      by_contra hne
      have h1 : (ket (Fin.append (permStateBits n 1)
          (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b)))).ofLp
          (Fin.append (permStateBits n 1)
            (Fin.append (fun _ : Fin (permWidth n) ↦ false) (blocksToBits b))) = 1 := by
        simp [ket]
      rw [← hket_eq] at h1
      simp [ket, Ne.symm hne] at h1
    have hq := congrFun hinit_eq
      (finCongr (Nat.add_assoc (n * permWidth n) (permWidth n) (n * m)) q)
    rw [hcast_assoc (permStateBits n 1) (fun _ ↦ false) (blocksToBits b) q, ← hq,
      hcast_assoc (fun _ ↦ false) (fun _ ↦ false) (blocksToBits b) q]
    by_cases hm : q ∈ permInitWires (qubitCountB m n) n
        (by rw [qubitCountB_eq, qubitCountA_eq]; omega)
    · rw [ite_eq_left hm, ite_eq_left (hmem_iff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (mt hmem_iff.mpr hm)]
  rw [hinit]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (disentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit)
        (ket (Fin.append (Fin.append (permStateBits n 1) (fun _ ↦ false)) (blocksToBits b))) =
      (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (t + 1)),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (by omega) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (by omega) σ)⁻¹ k)))) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, zero_add,
        Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Equiv.ext; intro x
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [huniv, Finset.sum_singleton, extendPermPrefix_one hn]
      simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (disentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (disentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      exact eval_disentanglingShuffleIter_sum (i := t + 1) (by omega) (by omega) b
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, extendPermPrefix_refl] using hmain

/-- **Theorem 2 (`theorem:DisentanglingShuffleCorrectness`, Eq. (4), `main.tex:379-381`)**:
For every `n ≥ 1`, `m : ℕ`, and arbitrary product data states `ψ : Fin n → Qubits m`, Algorithm 5
(`disentanglingShuffleSchedule m n`) prepares the uniform superposition over all `σ ∈ S_n` of the
permuted data register `⨂_k |ψ_{σ⁻¹(k)}⟩_{d:k}` entangled with the inverted word state `|σ⟩_p`,
leaving the ancilla register disentangled in `|0⟩_a`. -/
theorem theorem_disentanglingShuffle_correct {m n : ℕ} (hn : 1 ≤ n) (ψ : Fin n → Qubits m) :
    (disentanglingShuffleSchedule m n).toCircuit.eval
        (tensorQubits (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false)))
          (prodBlocksState ψ)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (tensorQubits (permKet n σ) (ket (fun _ ↦ false)))
            (prodBlocksState (fun k ↦ ψ (σ⁻¹ k))) := by
  rw [prodBlocksState_eq_sum, tensorQubits_sum_right]
  simp_rw [tensorQubits_smul_right, tensorQubits_ket, map_sum, map_smul,
    disentanglingShuffle_eval_basis hn, Finset.smul_sum]
  have hcomm :
      ∑ b : Fin n → Fin m → Bool,
        ∑ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, (ψ k).ofLp (b k)) •
            (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
              ket (Fin.append (Fin.append (permStateBits n σ) (fun _ : Fin (permWidth n) ↦ false))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ∑ b : Fin n → Fin m → Bool,
            (∏ k : Fin n, (ψ k).ofLp (b k)) •
              ket (Fin.append (Fin.append (permStateBits n σ) (fun _ : Fin (permWidth n) ↦ false))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]
  rw [hcomm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [prodBlocksState_comp_perm ψ σ, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tensorQubits_smul_right, permKet_eq_prodBlocksState, prodBlocksState_ket,
    ← permStateBits_eq_blocksToBits, tensorQubits_ket, tensorQubits_ket]

/-- **Corollary 3 (`corollary:DisentanglingStateGenerationCorrectness`, Eq. (2),
`main.tex:384-386`)**: For every `n ≥ 1`, Algorithm 3 (`disentanglingStatePrepSchedule n`) prepares
`(1 / √(n!)) ∑_{σ ∈ S_n} |σ⟩_p ⊗ |0⟩_a`, obtained as the `m = 0` specialization of Theorem 2. -/
theorem corollary_disentanglingStatePrep_correct {n : ℕ} (hn : 1 ≤ n) :
    (disentanglingStatePrepSchedule n).toCircuit.eval
        (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (permKet n σ) (ket (fun _ ↦ false)) := by
  let ψ0 : Fin n → Qubits 0 := fun _ ↦ ket (fun i : Fin 0 ↦ Fin.elim0 i)
  have hprod0 : ∀ σ : Equiv.Perm (Fin n),
      prodBlocksState (fun k ↦ ψ0 (σ⁻¹ k)) = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by
    intro σ
    rw [prodBlocksState_ket]
    congr 1
    funext i
    exact Fin.elim0 i
  have hthm := theorem_disentanglingShuffle_correct (m := 0) hn ψ0
  have h1 : prodBlocksState ψ0 = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by
    simpa using hprod0 1
  rw [h1, tensorQubits_ket_zero_right] at hthm
  simp_rw [hprod0, tensorQubits_ket_zero_right] at hthm
  exact hthm

/-! ### Exact Gate and Cycle Counts for `B` and `A` (Eqs. (12), (14), (17), (19)) -/

private theorem sum_finRange_eq_sum_Icc (i : ℕ) (f : ℕ → ℕ) :
    ((List.finRange i).map fun r ↦ f (r.val + 1)).sum = ∑ j ∈ Finset.Icc 1 i, f j := by
  rw [← Fin.sum_univ_def]
  let e : Fin i ≃ {j // j ∈ Finset.Icc 1 i} :=
    { toFun := fun r ↦ ⟨r.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      invFun := fun k ↦ ⟨k.val - 1, by
        have := (Finset.mem_Icc.mp k.2).1; have := (Finset.mem_Icc.mp k.2).2; omega⟩
      left_inv := fun r ↦ Fin.ext (Nat.add_sub_cancel r.val 1)
      right_inv := fun k ↦ Subtype.ext (by have := (Finset.mem_Icc.mp k.2).1; dsimp; omega) }
  rw [← Finset.sum_attach (Finset.Icc 1 i)]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private theorem sum_finRange_pred_eq_sum_Ico (n : ℕ) (f : ℕ → ℕ) :
    ((List.finRange (n - 1)).map fun r ↦ f (r.val + 1)).sum = ∑ i ∈ Finset.Ico 1 n, f i := by
  rw [sum_finRange_eq_sum_Icc]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- Exact gate count of `B` (`disentanglingShuffleSchedule`, Eq. (14), `main.tex:501-508`). -/
theorem disentanglingShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (disentanglingShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  rw [disentanglingShuffleSchedule, CircuitSchedule.gateCount_seq, permInitSchedule_gateCount,
    CircuitSchedule.gateCount_ofList, List.map_map]
  have hiter : ∀ i (hin : i < n),
      (disentanglingShuffleIter m n i hin).gateCount gc =
        (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) := by
    intro i hin
    rw [disentanglingShuffleIter, CircuitSchedule.gateCount_seq, CircuitSchedule.gateCount_seq,
      CircuitSchedule.gateCount_mapWires, disentSwapLoop, CircuitSchedule.gateCount_ofList,
      List.map_map, disentUncompLoop, CircuitSchedule.gateCount_ofList, List.map_map]
    simp only [Function.comp_def, CircuitSchedule.gateCount_seq,
      multiCtrlSubregSwapSchedule_gateCount, multiCtrlBitFlipSchedule_gateCount,
      disentUncompTargets, List.length_map, List.length_attach, length_setBitPositions,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    rw [sum_finRange_eq_sum_Icc i (fun j ↦ hammingWeight j * gc.mcx (numBits i))]
    ring
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.gateCount gc) ∘ fun r : Fin (n - 1) ↦
          disentanglingShuffleIter m n (r.val + 1) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (shuklaVedulaSchedule (r.val + 1)).gateCount gc +
          (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits (r.val + 1) + 1)) +
          ∑ j ∈ Finset.Icc 1 (r.val + 1), hammingWeight j * gc.mcx (numBits (r.val + 1)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply]
    exact hiter (r.val + 1) (by omega)
  rw [hmap, sum_finRange_pred_eq_sum_Ico n (fun i ↦ (shuklaVedulaSchedule i).gateCount gc +
      i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
      ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact cycle count of `B` (`disentanglingShuffleSchedule`, Eq. (19), `main.tex:557-563`). -/
theorem disentanglingShuffle_cycleCount (m n : ℕ) (gc : GateCosts) :
    (disentanglingShuffleSchedule m n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  rw [disentanglingShuffleSchedule, CircuitSchedule.cycleCount_seq, permInitSchedule_cycleCount,
    CircuitSchedule.cycleCount_ofList, List.map_map]
  have hiter : ∀ i (hin : i < n),
      (disentanglingShuffleIter m n i hin).cycleCount gc =
        (shuklaVedulaSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) := by
    intro i hin
    rw [disentanglingShuffleIter, CircuitSchedule.cycleCount_seq, CircuitSchedule.cycleCount_seq,
      CircuitSchedule.cycleCount_mapWires, disentSwapLoop, CircuitSchedule.cycleCount_ofList,
      List.map_map, disentUncompLoop, CircuitSchedule.cycleCount_ofList, List.map_map]
    simp only [Function.comp_def, CircuitSchedule.cycleCount_seq,
      multiCtrlSubregSwapSchedule_cycleCount, multiCtrlBitFlipSchedule_cycleCount,
      disentUncompTargets, List.length_map, List.length_attach, length_setBitPositions,
      List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    rw [sum_finRange_eq_sum_Icc i (fun j ↦ hammingWeight j * gc.mcx (numBits i))]
    ring
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.cycleCount gc) ∘ fun r : Fin (n - 1) ↦
          disentanglingShuffleIter m n (r.val + 1) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (shuklaVedulaSchedule (r.val + 1)).cycleCount gc +
          (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits (r.val + 1) + 1)) +
          ∑ j ∈ Finset.Icc 1 (r.val + 1), hammingWeight j * gc.mcx (numBits (r.val + 1)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply]
    exact hiter (r.val + 1) (by omega)
  rw [hmap, sum_finRange_pred_eq_sum_Ico n (fun i ↦ (shuklaVedulaSchedule i).cycleCount gc +
    i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
    ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i))]

/-- Exact gate count of `A` (`disentanglingStatePrepSchedule`, Eq. (12), `main.tex:484-489`). -/
theorem disentanglingStatePrep_gateCount (n : ℕ) (gc : GateCosts) :
    (disentanglingStatePrepSchedule n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * permWidth n * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  simpa only [disentanglingStatePrepSchedule, add_zero] using
    disentanglingShuffle_gateCount 0 n gc

/-- Exact cycle count of `A` (`disentanglingStatePrepSchedule`, Eq. (17), `main.tex:535-540`). -/
theorem disentanglingStatePrep_cycleCount (n : ℕ) (gc : GateCosts) :
    (disentanglingStatePrepSchedule n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).cycleCount gc +
          i * permWidth n * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
  simpa only [disentanglingStatePrepSchedule, add_zero] using
    disentanglingShuffle_cycleCount 0 n gc

end Papers.arxiv_2504_17965
