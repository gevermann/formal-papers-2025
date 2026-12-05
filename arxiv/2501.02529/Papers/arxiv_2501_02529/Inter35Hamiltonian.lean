module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_02529.Defs

/-!
# Hamiltonicity and Hamiltonian Paths of `G(3, 5, n)`

Formalization of Section 6.3, Table 4, and Appendix Tables 7–8 of Shamik Ghosh,
*Prime Multiple Missing Graphs* (`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`), proving that `G(3, 5, n) = G(3, n) ⊓ G(5, n)`
is Hamiltonian for every even `n > 2` and admits a Hamiltonian path for every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2501_02529.isEvenVertexBool`, `Papers.arxiv_2501_02529.nodupBool`,
  `Papers.arxiv_2501_02529.isChainBool`, `Papers.arxiv_2501_02529.g35AdjBool`,
  `Papers.arxiv_2501_02529.shiftSafeAdj35Bool`, `Papers.arxiv_2501_02529.strongAdj35Bool`:
  decidable boolean checkers for vertex membership, distinctness, chains, and `G(3, 5, n)`
  adjacencies (including shift-safe and modulo-`60`-invariant strong edges).
* `Papers.arxiv_2501_02529.checkHamCycle35`,
  `Papers.arxiv_2501_02529.isHamiltonian_of_checkHamCycle35_eq_true`:
  soundness of the finite-cycle checker turning valid `List ℕ` cycles into `IsHamiltonian`.
* `Papers.arxiv_2501_02529.iterBlock`, `Papers.arxiv_2501_02529.extendedCycle`,
  `Papers.arxiv_2501_02529.checkExtendable35`,
  `Papers.arxiv_2501_02529.isHamiltonian_of_checkExtendable35`:
  period-`30` cycle extension theorem (`m → m + 30 * k`) formalizing the four-block
  decomposition `(P1, P2, P3, P4)`.
* `Papers.arxiv_2501_02529.not_adj_g35_56_54`, `Papers.arxiv_2501_02529.not_adj_g35_20_30`,
  `Papers.arxiv_2501_02529.printedExtP2B48`, `Papers.arxiv_2501_02529.printedSplitC48`,
  `Papers.arxiv_2501_02529.printedExtC78`,
  `Papers.arxiv_2501_02529.not_valid_printed_p2_c48_c78`:
  explicit non-adjacency and duplicate-vertex counterexamples for the cycle typos in Appendix
  Table 7 and Section 6.3.
* `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_three_inf_five`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_primeMultipleMissingGraph_three_inf_five`:
  Hamiltonicity for all even `n > 2` and existence of Hamiltonian paths for all `n ≥ 1` in
  `G(3, 5, n)`.

## Source correspondence

* Section 6.3, line 847: `isHamiltonian_primeMultipleMissingGraph_three_inf_five`,
  `hasHamiltonianPath_primeMultipleMissingGraph_three_inf_five`.
* Table 4 and lines 902–950: `iterBlock`, `extendedCycle`, `checkExtendable35`,
  `isHamiltonian_of_checkExtendable35`.
* Appendix Table 5 (`\label{thamcycleg3n}`, `n ≤ 12`) and Appendix Table 7 (`\label{thc35n444}`,
  `14 ≤ n ≤ 44`): `checkHamCycle35`, `isHamiltonian_of_checkHamCycle35_eq_true`.
* Appendix Table 8 (`\label{thc35n4674}`, `46 ≤ n ≤ 74`):
  verified via `isHamiltonian_of_checkExtendable35`.

## Formalization Notes

* In Appendix Table 7 (`\label{thc35n444}`, line 1084), the listed `n = 28` cycle contains adjacent
  entries `(56, 54)`, which do not form an edge in `G(3, 5, 28)` since `(56 + 54) / 2 = 55 = 5 * 11`
  (`not_adj_g35_56_54`); swapping `30` and `54` gives a valid Hamiltonian cycle.
* In Appendix Table 7 (`\label{thc35n444}`, line 1086), the listed `n = 30` cycle contains adjacent
  entries `(20, 30)`, which do not form an edge in `G(3, 5, 30)` since `(20 + 30) / 2 = 25 = 5 * 5`
  (`not_adj_g35_20_30`); swapping `30` and `42` gives a valid Hamiltonian cycle.
* In the Section 6.3 prose example for `n = 48` (lines 907, 909, 914, 932, 936), `P_2` prints
  `18` instead of `6` (duplicating `18` from `P_4` and omitting `6 ∈ evenVertexSet 48`;
  `not_valid_printed_p2_c48_c78`), whereas Appendix Table 8 (`\label{thc35n4674}`, line 1112) and
  the unsplit `C_{48}` listing (line 905) correctly contain `6`.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section Checkers

/-- Boolean checker testing whether `x : ℕ` lies in `evenVertexSet n`. -/
def isEvenVertexBool (n x : ℕ) : Bool :=
  x % 2 == 0 && decide (2 ≤ x) && decide (x ≤ 2 * n)

/-- Definitional expansion of `isEvenVertexBool`. -/
theorem isEvenVertexBool_def (n x : ℕ) :
    isEvenVertexBool n x = (x % 2 == 0 && decide (2 ≤ x) && decide (x ≤ 2 * n)) :=
  rfl

/-- Logical characterization of `isEvenVertexBool`. -/
@[simp]
theorem isEvenVertexBool_eq_true (n x : ℕ) :
    isEvenVertexBool n x = true ↔ x ∈ evenVertexSet n := by
  rw [isEvenVertexBool_def, mem_evenVertexSet_iff, Nat.even_iff]
  simp [and_assoc]

/-- Boolean checker testing whether a `List ℕ` has no duplicate elements. -/
def nodupBool : List ℕ → Bool
  | [] => true
  | a :: t => !(t.elem a) && nodupBool t

/-- Logical characterization of `nodupBool`. -/
@[simp]
theorem nodupBool_eq_true (l : List ℕ) : nodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupBool]
  | cons a t ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.elem_eq_contains, List.contains_iff_mem, List.nodup_cons]
    rw [ih]

/-- Boolean checker testing whether consecutive elements of a `List ℕ` satisfy `r`. -/
def isChainBool (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => r a b && isChainBool r (b :: t)

/-- Logical characterization of `isChainBool`. -/
@[simp]
theorem isChainBool_eq_true (r : ℕ → ℕ → Bool) (l : List ℕ) :
    isChainBool r l = true ↔ l.IsChain (fun a b ↦ r a b = true) := by
  match l with
  | [] => simp [isChainBool]
  | [a] => simp [isChainBool]
  | a :: b :: t =>
    simp only [isChainBool, Bool.and_eq_true, List.isChain_cons_cons]
    rw [isChainBool_eq_true r (b :: t)]

/-- Boolean adjacency predicate on `ℕ` matching
`primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n` on `evenVertexSet n`. -/
def g35AdjBool (a b : ℕ) : Bool :=
  let s := (a + b) / 2
  let d := Nat.dist a b / 2
  (a + b) % 4 == 2 &&
    (s % 3 != 0 || decide (s ≤ 3)) &&
    (d % 3 != 0 || decide (d ≤ 3)) &&
    (s % 5 != 0 || decide (s ≤ 5)) &&
    (d % 5 != 0 || decide (d ≤ 5))

/-- Definitional expansion of `g35AdjBool`. -/
theorem g35AdjBool_def (a b : ℕ) :
    g35AdjBool a b =
      ((a + b) % 4 == 2 &&
        ((a + b) / 2 % 3 != 0 || decide ((a + b) / 2 ≤ 3)) &&
        (Nat.dist a b / 2 % 3 != 0 || decide (Nat.dist a b / 2 ≤ 3)) &&
        ((a + b) / 2 % 5 != 0 || decide ((a + b) / 2 ≤ 5)) &&
        (Nat.dist a b / 2 % 5 != 0 || decide (Nat.dist a b / 2 ≤ 5))) :=
  rfl

/-- Characterization of adjacency in `primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n`
via `g35AdjBool`. -/
theorem adj_iff_g35AdjBool {n : ℕ} (a b : evenVertexSet n) :
    (primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n).Adj a b ↔
      g35AdjBool a.1 b.1 = true := by
  rw [inf_adj, primeMultipleMissingGraph_adj_iff_mod4, primeMultipleMissingGraph_adj_iff_mod4,
    isNonTrivialMultiple_iff_dvd_and_lt (by omega),
    isNonTrivialMultiple_iff_dvd_and_lt (by omega),
    isNonTrivialMultiple_iff_dvd_and_lt (by omega),
    isNonTrivialMultiple_iff_dvd_and_lt (by omega),
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    g35AdjBool_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    not_and, not_lt]
  constructor
  · rintro ⟨⟨hmod, h3s, h3d⟩, ⟨_, h5s, h5d⟩⟩
    refine ⟨⟨⟨⟨hmod, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : (a.1 + b.1) / 2 % 3 = 0
      · exact Or.inr (h3s h)
      · exact Or.inl h
    · by_cases h : Nat.dist a.1 b.1 / 2 % 3 = 0
      · exact Or.inr (h3d h)
      · exact Or.inl h
    · by_cases h : (a.1 + b.1) / 2 % 5 = 0
      · exact Or.inr (h5s h)
      · exact Or.inl h
    · by_cases h : Nat.dist a.1 b.1 / 2 % 5 = 0
      · exact Or.inr (h5d h)
      · exact Or.inl h
  · rintro ⟨⟨⟨⟨hmod, h3s⟩, h3d⟩, h5s⟩, h5d⟩
    refine ⟨⟨hmod, fun hdvd ↦ h3s.elim (fun h ↦ False.elim (h hdvd)) id,
        fun hdvd ↦ h3d.elim (fun h ↦ False.elim (h hdvd)) id⟩,
      ⟨hmod, fun hdvd ↦ h5s.elim (fun h ↦ False.elim (h hdvd)) id,
        fun hdvd ↦ h5d.elim (fun h ↦ False.elim (h hdvd)) id⟩⟩

/-- Shift-safe `G(3, 5)` adjacency: `g35AdjBool a b` holds and `(a + b) / 2 ∉ {3, 5}`, ensuring
simultaneous shifts `(a + 60 * k, b + 60 * k)` remain adjacent for all `k : ℕ`. -/
def shiftSafeAdj35Bool (a b : ℕ) : Bool :=
  g35AdjBool a b && (a + b) / 2 != 3 && (a + b) / 2 != 5

/-- Definitional expansion of `shiftSafeAdj35Bool`. -/
theorem shiftSafeAdj35Bool_def (a b : ℕ) :
    shiftSafeAdj35Bool a b = (g35AdjBool a b && (a + b) / 2 != 3 && (a + b) / 2 != 5) :=
  rfl

/-- Strong `G(3, 5)` adjacency: `(a + b) % 4 = 2` and neither `a + b` nor `Nat.dist a b` is
divisible by `6` or `10`, ensuring `(a + 60 * k, b)` remains adjacent for all `k : ℕ`. -/
def strongAdj35Bool (a b : ℕ) : Bool :=
  (a + b) % 4 == 2 &&
    (a + b) % 6 != 0 && Nat.dist a b % 6 != 0 &&
    (a + b) % 10 != 0 && Nat.dist a b % 10 != 0

/-- Definitional expansion of `strongAdj35Bool`. -/
theorem strongAdj35Bool_def (a b : ℕ) :
    strongAdj35Bool a b =
      ((a + b) % 4 == 2 &&
        (a + b) % 6 != 0 && Nat.dist a b % 6 != 0 &&
        (a + b) % 10 != 0 && Nat.dist a b % 10 != 0) :=
  rfl

/-- Boolean checker verifying that `L : List ℕ` represents a valid Hamiltonian cycle of `G(3, 5, n)`
for `3 ≤ n`. -/
def checkHamCycle35 (n : ℕ) (L : List ℕ) : Bool :=
  decide (3 ≤ n) &&
    L.length == n &&
    nodupBool L &&
    L.all (isEvenVertexBool n) &&
    match L with
    | [] => false
    | a :: t => isChainBool g35AdjBool (a :: t) &&
        g35AdjBool ((a :: t).getLast (List.cons_ne_nil a t)) a

/-- Definitional expansion of `checkHamCycle35`. -/
theorem checkHamCycle35_def (n : ℕ) (L : List ℕ) :
    checkHamCycle35 n L =
      (decide (3 ≤ n) &&
        L.length == n &&
        nodupBool L &&
        L.all (isEvenVertexBool n) &&
        match L with
        | [] => false
        | a :: t => isChainBool g35AdjBool (a :: t) &&
            g35AdjBool ((a :: t).getLast (List.cons_ne_nil a t)) a) :=
  rfl

end Checkers

section CycleSoundness

private lemma isChain_getElem {α : Type*} {r : α → α → Prop} {l : List α}
    (h : l.IsChain r) {i : ℕ} (hi : i + 1 < l.length) :
    r l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 (by simpa using hi)

private lemma isHamiltonian_of_list {n : ℕ} (hn : 3 ≤ n) (L : List ℕ) (hlen : L.length = n)
    (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ evenVertexSet n)
    (hchain : L.IsChain (fun a b ↦ g35AdjBool a b = true))
    (hclose : g35AdjBool (L[n - 1]'(by omega)) (L[0]'(by omega)) = true) :
    (primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n).IsHamiltonian := by
  let G := primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n
  rw [isHamiltonian_iff_cycleGraph_isContained (by rw [card_evenVertexSet]; exact hn),
    card_evenVertexSet]
  let f : Fin n → evenVertexSet n := fun i ↦
    ⟨L[i.val]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Subtype.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hstep : ∀ {a b : Fin n}, (b - a).val = 1 → G.Adj (f a) (f b) := by
    intro a b hab
    rw [adj_iff_g35AdjBool]
    by_cases ha : a.val + 1 < n
    · have hle : a ≤ b := by
        by_contra! hlt
        rw [Fin.coe_sub_iff_lt.mpr hlt] at hab
        omega
      rw [Fin.sub_val_of_le hle] at hab
      have hb : b.val = a.val + 1 := by omega
      change g35AdjBool L[a.val] L[b.val] = true
      simp_rw [hb]
      exact isChain_getElem hchain (by omega)
    · have ha_eq : a.val = n - 1 := by omega
      have hlt : b < a := by
        by_contra! hle
        rw [Fin.sub_val_of_le hle] at hab
        omega
      rw [Fin.coe_sub_iff_lt.mpr hlt] at hab
      have hb_eq : b.val = 0 := by omega
      change g35AdjBool L[a.val] L[b.val] = true
      simp_rw [ha_eq, hb_eq]
      exact hclose
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
  rw [cycleGraph_adj'] at hij
  rcases hij with h | h
  · exact (hstep h).symm
  · exact hstep h

/-- If `checkHamCycle35 n L = true`, then
`primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n` is Hamiltonian. -/
theorem isHamiltonian_of_checkHamCycle35_eq_true {n : ℕ} {L : List ℕ}
    (hcheck : checkHamCycle35 n L = true) :
    (primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n).IsHamiltonian := by
  rw [checkHamCycle35_def] at hcheck
  cases L with
  | nil => simp at hcheck
  | cons a t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, nodupBool_eq_true,
      List.all_eq_true, isEvenVertexBool_eq_true, isChainBool_eq_true] at hcheck
    obtain ⟨⟨⟨⟨hn, hlen⟩, hnd⟩, hmem⟩, hchain, hclose⟩ := hcheck
    have hlast : (a :: t).getLast (List.cons_ne_nil a t) = (a :: t)[n - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [hlast] at hclose
    exact isHamiltonian_of_list hn (a :: t) hlen hnd hmem hchain hclose

end CycleSoundness

section Period30Extension

/-- Iterated period-`30` middle block `P2 ++ (P2 + 60) ++ ... ++ (P2 + 60 * k)`. -/
def iterBlock (P2 : List ℕ) : ℕ → List ℕ
  | 0 => P2
  | k + 1 => iterBlock P2 k ++ P2.map (· + 60 * (k + 1))

/-- Definitional expansion of `iterBlock`. -/
theorem iterBlock_def (P2 : List ℕ) :
    iterBlock P2 = fun k ↦ match k with
      | 0 => P2
      | k + 1 => iterBlock P2 k ++ P2.map (· + 60 * (k + 1)) := by
  funext k
  cases k <;> rfl

/-- Extended vertex sequence `P1 ++ iterBlock P2 k ++ P3.map (· + 60 * k) ++ P4` forming a
Hamiltonian cycle of `G(3, 5, m + 30 * k)`. -/
def extendedCycle (P1 P2 P3 P4 : List ℕ) (k : ℕ) : List ℕ :=
  P1 ++ iterBlock P2 k ++ P3.map (· + 60 * k) ++ P4

/-- Definitional expansion of `extendedCycle`. -/
theorem extendedCycle_def (P1 P2 P3 P4 : List ℕ) (k : ℕ) :
    extendedCycle P1 P2 P3 P4 k = P1 ++ iterBlock P2 k ++ P3.map (· + 60 * k) ++ P4 :=
  rfl

/-- Boolean checker verifying the period-`30` four-block extension invariants for a split
`(P1, P2, P3, P4)` of `G(3, 5, m)` at base size `m`. -/
def checkExtendable35 (m : ℕ) (P1 P2 P3 P4 : List ℕ) : Bool :=
  match P1, P2, P3, P4 with
  | a1 :: t1, a2 :: t2, a3 :: t3, a4 :: t4 =>
    let l1 := a1 :: t1
    let l2 := a2 :: t2
    let l3 := a3 :: t3
    let l4 := a4 :: t4
    let s0 := l1 ++ l4
    let full := l1 ++ l2 ++ l3 ++ l4
    l2.length == 30 &&
      full.length == m &&
      nodupBool full &&
      full.all (isEvenVertexBool m) &&
      s0.all (fun x ↦ decide (x ≤ 60)) &&
      (List.range 30).all (fun j ↦
        let e := 2 * (j + 1)
        if s0.elem e then l2.elem (e + 60) else l2.elem e) &&
      l2.all (fun x ↦
        (decide (x ≤ 60) && !(s0.elem x)) ||
          (decide (62 ≤ x) && decide (x ≤ 120) && s0.elem (x - 60))) &&
      isChainBool g35AdjBool l1 &&
      g35AdjBool (l1.getLast (List.cons_ne_nil a1 t1)) a2 &&
      isChainBool shiftSafeAdj35Bool l2 &&
      shiftSafeAdj35Bool (l2.getLast (List.cons_ne_nil a2 t2)) (a2 + 60) &&
      shiftSafeAdj35Bool (l2.getLast (List.cons_ne_nil a2 t2)) a3 &&
      isChainBool shiftSafeAdj35Bool l3 &&
      strongAdj35Bool (l3.getLast (List.cons_ne_nil a3 t3)) a4 &&
      isChainBool g35AdjBool l4 &&
      g35AdjBool (l4.getLast (List.cons_ne_nil a4 t4)) a1
  | _, _, _, _ => false

/-- Definitional expansion of `checkExtendable35`. -/
theorem checkExtendable35_def (m : ℕ) (P1 P2 P3 P4 : List ℕ) :
    checkExtendable35 m P1 P2 P3 P4 =
      match P1, P2, P3, P4 with
      | a1 :: t1, a2 :: t2, a3 :: t3, a4 :: t4 =>
        let l1 := a1 :: t1
        let l2 := a2 :: t2
        let l3 := a3 :: t3
        let l4 := a4 :: t4
        let s0 := l1 ++ l4
        let full := l1 ++ l2 ++ l3 ++ l4
        l2.length == 30 &&
          full.length == m &&
          nodupBool full &&
          full.all (isEvenVertexBool m) &&
          s0.all (fun x ↦ decide (x ≤ 60)) &&
          (List.range 30).all (fun j ↦
            let e := 2 * (j + 1)
            if s0.elem e then l2.elem (e + 60) else l2.elem e) &&
          l2.all (fun x ↦
            (decide (x ≤ 60) && !(s0.elem x)) ||
              (decide (62 ≤ x) && decide (x ≤ 120) && s0.elem (x - 60))) &&
          isChainBool g35AdjBool l1 &&
          g35AdjBool (l1.getLast (List.cons_ne_nil a1 t1)) a2 &&
          isChainBool shiftSafeAdj35Bool l2 &&
          shiftSafeAdj35Bool (l2.getLast (List.cons_ne_nil a2 t2)) (a2 + 60) &&
          shiftSafeAdj35Bool (l2.getLast (List.cons_ne_nil a2 t2)) a3 &&
          isChainBool shiftSafeAdj35Bool l3 &&
          strongAdj35Bool (l3.getLast (List.cons_ne_nil a3 t3)) a4 &&
          isChainBool g35AdjBool l4 &&
          g35AdjBool (l4.getLast (List.cons_ne_nil a4 t4)) a1
      | _, _, _, _ => false :=
  rfl

private lemma g35AdjBool_of_shiftSafeAdj35Bool {a b : ℕ}
    (h : shiftSafeAdj35Bool a b = true) : g35AdjBool a b = true := by
  rw [shiftSafeAdj35Bool_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

private lemma g35AdjBool_add_sixty {a b : ℕ} (h : shiftSafeAdj35Bool a b = true) (k : ℕ) :
    g35AdjBool (a + 60 * k) (b + 60 * k) = true := by
  rw [shiftSafeAdj35Bool_def, g35AdjBool_def] at h
  rw [g35AdjBool_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hmod, h3s⟩, h3d⟩, h5s⟩, h5d⟩, hne3⟩, hne5⟩ := h
  have hsum : (a + 60 * k + (b + 60 * k)) / 2 = (a + b) / 2 + 60 * k := by omega
  have hdist : Nat.dist (a + 60 * k) (b + 60 * k) = Nat.dist a b := by
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab, Nat.dist_eq_sub_of_le (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le_right hba, Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have h3_orig : (a + b) / 2 % 3 ≠ 0 := by rcases h3s with h | h <;> omega
  have h5_orig : (a + b) / 2 % 5 ≠ 0 := by rcases h5s with h | h <;> omega
  rw [hsum, hdist]
  refine ⟨⟨⟨⟨by omega, Or.inl (by omega)⟩, h3d⟩, Or.inl (by omega)⟩, h5d⟩

private lemma g35AdjBool_add_left_of_strongAdj35Bool {a b : ℕ}
    (h : strongAdj35Bool a b = true) (k : ℕ) :
    g35AdjBool (a + 60 * k) b = true := by
  rw [strongAdj35Bool_def] at h
  rw [g35AdjBool_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨hmod, h6s⟩, h6d⟩, h10s⟩, h10d⟩ := h
  have hdist_par : Nat.dist a b % 2 = 0 := by
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab]; omega
    · rw [Nat.dist_eq_sub_of_le_right hba]; omega
  have hdist_shift : Nat.dist (a + 60 * k) b % 2 = 0 ∧
      Nat.dist (a + 60 * k) b % 6 ≠ 0 ∧ Nat.dist (a + 60 * k) b % 10 ≠ 0 := by
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab] at h6d h10d hdist_par
      rcases le_total (a + 60 * k) b with h1 | h1
      · rw [Nat.dist_eq_sub_of_le h1]
        refine ⟨by omega, ?_, ?_⟩ <;> omega
      · rw [Nat.dist_eq_sub_of_le_right h1]
        refine ⟨by omega, ?_, ?_⟩ <;> omega
    · rw [Nat.dist_eq_sub_of_le_right hba] at h6d h10d hdist_par
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      refine ⟨by omega, ?_, ?_⟩ <;> omega
  refine ⟨⟨⟨⟨by omega, Or.inl (by omega)⟩, Or.inl (by omega)⟩,
    Or.inl (by omega)⟩, Or.inl (by omega)⟩

private lemma nodup_append3_insert {α : Type*} {a b₁ b₂ d : List α}
    (habd : (a ++ b₁ ++ d).Nodup) (hb₂ : b₂.Nodup)
    (hdisj : ∀ x ∈ b₂, x ∉ a ++ b₁ ++ d) :
    (a ++ (b₁ ++ b₂) ++ d).Nodup := by
  simp only [List.nodup_append, List.mem_append] at habd hdisj ⊢
  obtain ⟨⟨ha, hb₁, hab₁⟩, hd, hab₁d⟩ := habd
  refine ⟨⟨ha, ⟨hb₁, hb₂, fun x hx₁ y hy₂ hxy ↦ hdisj y hy₂ (Or.inl (Or.inr (hxy ▸ hx₁)))⟩,
    fun x hxa y hy₁₂ hxy ↦ ?_⟩, hd, fun x hx₁₂ y hyd hxy ↦ ?_⟩
  · rcases hy₁₂ with hy₁ | hy₂
    · exact hab₁ x hxa y hy₁ hxy
    · exact hdisj y hy₂ (Or.inl (Or.inl (hxy ▸ hxa)))
  · rcases hx₁₂ with hx₁ | hx₁ | hx₂
    · exact hab₁d x (Or.inl hx₁) y hyd hxy
    · exact hab₁d x (Or.inr hx₁) y hyd hxy
    · exact hdisj x hx₂ (Or.inr (hxy ▸ hyd))

private lemma nodup_append4_middle {α : Type*} {a b c d : List α}
    (habd : (a ++ b ++ d).Nodup) (hc : c.Nodup)
    (hdisj : ∀ x ∈ c, x ∉ a ++ b ++ d) :
    (a ++ b ++ c ++ d).Nodup := by
  simp only [List.nodup_append, List.mem_append] at habd hdisj ⊢
  obtain ⟨⟨ha, hb, hab⟩, hd, habd'⟩ := habd
  refine ⟨⟨⟨ha, hb, hab⟩, hc, fun x hx₁₂ y hyc hxy ↦ hdisj y hyc (Or.inl (hxy ▸ hx₁₂))⟩, hd,
    fun x hx₁₂₃ y hyd hxy ↦ ?_⟩
  rcases hx₁₂₃ with hx₁₂ | hxc
  · exact habd' x hx₁₂ y hyd hxy
  · exact hdisj x hxc (Or.inr (hxy ▸ hyd))

private lemma iterBlock_ne_nil {a2 : ℕ} {t2 : List ℕ} (k : ℕ) :
    iterBlock (a2 :: t2) k ≠ [] := by
  induction k with
  | zero => simp [iterBlock]
  | succ k ih => simp [iterBlock, ih]

private lemma iterBlock_length {P2 : List ℕ} (hP2 : P2.length = 30) (k : ℕ) :
    (iterBlock P2 k).length = 30 * (k + 1) := by
  induction k with
  | zero => simp [iterBlock, hP2]
  | succ k ih =>
    simp only [iterBlock, List.length_append, List.length_map, ih, hP2]
    omega

private lemma iterBlock_head {a2 : ℕ} {t2 : List ℕ} (k : ℕ) :
    (iterBlock (a2 :: t2) k).head (iterBlock_ne_nil k) = a2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterBlock]
    rw [List.head_append_of_ne_nil (iterBlock_ne_nil k)]
    exact ih

private lemma iterBlock_getLast {a2 : ℕ} {t2 : List ℕ} (k : ℕ) :
    (iterBlock (a2 :: t2) k).getLast (iterBlock_ne_nil k) =
      (a2 :: t2).getLast (List.cons_ne_nil a2 t2) + 60 * k := by
  induction k with
  | zero => simp [iterBlock]
  | succ k _ =>
    simp only [iterBlock]
    have hne : (a2 :: t2).map (· + 60 * (k + 1)) ≠ [] := by simp
    rw [List.getLast_append_of_ne_nil _ hne, List.getLast_map hne]

private lemma iterBlock_isChain {a2 : ℕ} {t2 : List ℕ}
    (hchain : (a2 :: t2).IsChain (fun u v ↦ shiftSafeAdj35Bool u v = true))
    (hloop : shiftSafeAdj35Bool ((a2 :: t2).getLast (List.cons_ne_nil a2 t2)) (a2 + 60) = true)
    (k : ℕ) :
    (iterBlock (a2 :: t2) k).IsChain (fun u v ↦ g35AdjBool u v = true) := by
  induction k with
  | zero =>
    exact hchain.imp fun _ _ h ↦ g35AdjBool_of_shiftSafeAdj35Bool h
  | succ k ih =>
    simp only [iterBlock]
    refine ih.append ?_ ?_
    · rw [List.isChain_map]
      exact hchain.imp fun _ _ h ↦ g35AdjBool_add_sixty h (k + 1)
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast (iterBlock_ne_nil k)] at hx
      rw [List.head?_eq_some_head (by simp)] at hy
      cases hx
      cases hy
      rw [iterBlock_getLast k, List.head_map, List.head_cons]
      have h' := g35AdjBool_add_sixty hloop k
      rwa [show a2 + 60 + 60 * k = a2 + 60 * (k + 1) by omega] at h'

private lemma ext_hl2_iff {m : ℕ} {l1 l2 l3 l4 : List ℕ}
    (hfull_mem : ∀ x ∈ l1 ++ l2 ++ l3 ++ l4, x ∈ evenVertexSet m)
    (hrange : ∀ j < 30,
      (if 2 * (j + 1) ∈ l1 ++ l4 then l2.contains (2 * (j + 1) + 60)
       else l2.contains (2 * (j + 1))) = true)
    (hl2_prop : ∀ x ∈ l2,
      x ≤ 60 ∧ (l1 ++ l4).contains x ≠ true ∨ (62 ≤ x ∧ x ≤ 120) ∧ x - 60 ∈ l1 ++ l4) :
    ∀ x, x ∈ l2 ↔
      (Even x ∧ 2 ≤ x ∧ x ≤ 60 ∧ x ∉ l1 ++ l4) ∨
        (Even x ∧ 62 ≤ x ∧ x ≤ 120 ∧ x - 60 ∈ l1 ++ l4) := by
  intro x
  constructor
  · intro hx
    have hmx := (mem_evenVertexSet_iff m x).mp (hfull_mem x
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
    rcases hl2_prop x hx with ⟨hx60, hx_not⟩ | ⟨⟨hx62, hx120⟩, hx60_mem⟩
    · exact Or.inl ⟨hmx.1, hmx.2.1, hx60, fun hm ↦ hx_not (List.contains_iff_mem.mpr hm)⟩
    · exact Or.inr ⟨hmx.1, hx62, hx120, hx60_mem⟩
  · rintro (⟨heven, h2, h60, hx_not⟩ | ⟨heven, h62, h120, hx60_mem⟩)
    · rw [Nat.even_iff] at heven
      have hj := hrange (x / 2 - 1) (by omega)
      rw [show 2 * (x / 2 - 1 + 1) = x by omega] at hj
      simp only [hx_not, ↓reduceIte, List.contains_iff_mem] at hj
      exact hj
    · rw [Nat.even_iff] at heven
      have hj := hrange ((x - 60) / 2 - 1) (by omega)
      rw [show 2 * ((x - 60) / 2 - 1 + 1) = x - 60 by omega] at hj
      simp only [hx60_mem, ↓reduceIte, List.contains_iff_mem] at hj
      rwa [show x - 60 + 60 = x by omega] at hj

private lemma ext_prefix_inv {l1 l2 l3 l4 : List ℕ}
    (hfull_nd : (l1 ++ l2 ++ l3 ++ l4).Nodup)
    (hs0_mem : ∀ x ∈ l1 ++ l4, Even x ∧ 2 ≤ x ∧ x ≤ 60)
    (hl2_iff : ∀ x, x ∈ l2 ↔
      (Even x ∧ 2 ≤ x ∧ x ≤ 60 ∧ x ∉ l1 ++ l4) ∨
        (Even x ∧ 62 ≤ x ∧ x ≤ 120 ∧ x - 60 ∈ l1 ++ l4)) :
    ∀ t : ℕ, (l1 ++ iterBlock l2 t ++ l4).Nodup ∧
      ∀ x, x ∈ l1 ++ iterBlock l2 t ++ l4 ↔
        (Even x ∧ 2 ≤ x ∧ x ≤ 60 * (t + 1)) ∨
          (60 * (t + 1) < x ∧ x - 60 * (t + 1) ∈ l1 ++ l4) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [iterBlock, List.nodup_append, List.mem_append] at hfull_nd ⊢
      obtain ⟨⟨⟨h1, h2, h12⟩, _, _⟩, h4, h1234⟩ := hfull_nd
      exact ⟨⟨h1, h2, h12⟩, h4, fun x hx12 y hy4 hxy ↦ h1234 x (Or.inl hx12) y hy4 hxy⟩
    · simp only [iterBlock, List.mem_append, Nat.zero_add, mul_one]
      constructor
      · rintro ((hx1 | hx2) | hx4)
        · exact Or.inl (hs0_mem x (List.mem_append_left _ hx1))
        · rcases (hl2_iff x).mp hx2 with ⟨he, h2, h60, _⟩ | ⟨_, h62, _, hx60⟩
          · exact Or.inl ⟨he, h2, h60⟩
          · exact Or.inr ⟨by omega, List.mem_append.mp hx60⟩
        · exact Or.inl (hs0_mem x (List.mem_append_right _ hx4))
      · rintro (⟨he, h2, h60⟩ | ⟨h60lt, hx60⟩)
        · by_cases hx_s0 : x ∈ l1 ++ l4
          · rcases List.mem_append.mp hx_s0 with h1 | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h4
          · exact Or.inl (Or.inr ((hl2_iff x).mpr (Or.inl ⟨he, h2, h60, hx_s0⟩)))
        · obtain ⟨he60, _, _⟩ := hs0_mem (x - 60) (List.mem_append.mpr hx60)
          rw [Nat.even_iff] at he60
          exact Or.inl (Or.inr ((hl2_iff x).mpr
            (Or.inr ⟨Nat.even_iff.mpr (by omega), by omega, by omega,
              List.mem_append.mpr hx60⟩)))
  | succ t ih =>
    obtain ⟨ih_nd, ih_mem⟩ := ih
    have hl2_nd : l2.Nodup := by
      simp only [List.nodup_append] at hfull_nd
      exact hfull_nd.1.1.2.1
    have hmap_nd : (l2.map (· + 60 * (t + 1))).Nodup := hl2_nd.map (fun u v huv ↦ by omega)
    have hdisj : ∀ x ∈ l2.map (· + 60 * (t + 1)), x ∉ l1 ++ iterBlock l2 t ++ l4 := by
      intro x hx hx_prev
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [ih_mem] at hx_prev
      rcases (hl2_iff y).mp hy with ⟨_, _, _, hy_not⟩ | ⟨_, _, _, _⟩
      · rcases hx_prev with ⟨_, _, hle⟩ | ⟨_, hmem⟩
        · omega
        · rw [show y + 60 * (t + 1) - 60 * (t + 1) = y by omega] at hmem
          exact hy_not hmem
      · rcases hx_prev with ⟨_, _, _⟩ | ⟨_, hmem⟩
        · omega
        · have hle60 := (hs0_mem _ hmem).2.2
          omega
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [iterBlock_def]
      exact nodup_append3_insert ih_nd hmap_nd hdisj
    · have hstep : iterBlock l2 (t + 1) = iterBlock l2 t ++ l2.map (· + 60 * (t + 1)) := rfl
      have hsplit : x ∈ l1 ++ (iterBlock l2 t ++ l2.map (· + 60 * (t + 1))) ++ l4 ↔
          x ∈ l1 ++ iterBlock l2 t ++ l4 ∨ ∃ y ∈ l2, y + 60 * (t + 1) = x := by
        simp only [List.mem_append, List.mem_map]
        exact ⟨fun h ↦ by
          rcases h with (h | h | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h
          · exact Or.inl (Or.inr h),
          fun h ↦ by
          rcases h with ((h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inr h))⟩
      rw [hstep, hsplit, ih_mem]
      constructor
      · rintro ((⟨he, h2, hle⟩ | ⟨hlt, hmem⟩) | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨he, h2, by omega⟩
        · obtain ⟨he60, _, _⟩ := hs0_mem _ hmem
          rw [Nat.even_iff] at he60
          exact Or.inl ⟨Nat.even_iff.mpr (by omega), by omega, by omega⟩
        · rcases (hl2_iff y).mp hy with ⟨he, h2, h60, _⟩ | ⟨he, h62, h120, hy60⟩
          · rw [Nat.even_iff] at he
            exact Or.inl ⟨Nat.even_iff.mpr (by omega), by omega, by omega⟩
          · refine Or.inr ⟨by omega, ?_⟩
            rwa [show y + 60 * (t + 1) - 60 * (t + 2) = y - 60 by omega]
      · rintro (⟨he, h2, hle⟩ | ⟨hlt, hmem⟩)
        · by_cases hle1 : x ≤ 60 * (t + 1)
          · exact Or.inl (Or.inl ⟨he, h2, hle1⟩)
          · by_cases hs : x - 60 * (t + 1) ∈ l1 ++ l4
            · exact Or.inl (Or.inr ⟨by omega, hs⟩)
            · rw [Nat.even_iff] at he
              refine Or.inr ⟨x - 60 * (t + 1), ?_, by omega⟩
              exact (hl2_iff _).mpr
                (Or.inl ⟨Nat.even_iff.mpr (by omega), by omega, by omega, hs⟩)
        · obtain ⟨he60, _, _⟩ := hs0_mem _ hmem
          rw [Nat.even_iff] at he60
          refine Or.inr ⟨x - 60 * (t + 1), ?_, by omega⟩
          refine (hl2_iff _).mpr (Or.inr ⟨Nat.even_iff.mpr (by omega), by omega, by omega, ?_⟩)
          rwa [show x - 60 * (t + 1) - 60 = x - 60 * (t + 2) by omega]

private lemma ext_hl3_prop {m : ℕ} {l1 l2 l3 l4 : List ℕ}
    (hfull_nd : (l1 ++ l2 ++ l3 ++ l4).Nodup)
    (hfull_mem : ∀ x ∈ l1 ++ l2 ++ l3 ++ l4, x ∈ evenVertexSet m)
    (hs0_mem : ∀ x ∈ l1 ++ l4, Even x ∧ 2 ≤ x ∧ x ≤ 60)
    (hl2_iff : ∀ x, x ∈ l2 ↔
      (Even x ∧ 2 ≤ x ∧ x ≤ 60 ∧ x ∉ l1 ++ l4) ∨
        (Even x ∧ 62 ≤ x ∧ x ≤ 120 ∧ x - 60 ∈ l1 ++ l4)) :
    ∀ y ∈ l3, Even y ∧ 60 < y ∧ y ≤ 2 * m ∧ y - 60 ∉ l1 ++ l4 := by
  intro y hy
  have hmy := (mem_evenVertexSet_iff m y).mp
    (hfull_mem y (List.mem_append_left _ (List.mem_append_right _ hy)))
  have hy_not124 : y ∉ l1 ++ l2 ++ l4 := by
    simp only [List.nodup_append, List.mem_append] at hfull_nd
    obtain ⟨⟨⟨_, _, _⟩, _, h123⟩, _, h1234⟩ := hfull_nd
    intro hy124
    simp only [List.mem_append] at hy124
    rcases hy124 with (hy1 | hy2) | hy4
    · exact h123 y (Or.inl hy1) y hy rfl
    · exact h123 y (Or.inr hy2) y hy rfl
    · exact h1234 y (Or.inr hy) y hy4 rfl
  have hy_not_s0 : y ∉ l1 ++ l4 := by
    intro hys0
    rcases List.mem_append.mp hys0 with h1 | h4
    · exact hy_not124 (List.mem_append_left _ (List.mem_append_left _ h1))
    · exact hy_not124 (List.mem_append_right _ h4)
  have hy_not_l2 : y ∉ l2 := fun h2 ↦
    hy_not124 (List.mem_append_left _ (List.mem_append_right _ h2))
  have hy60 : 60 < y := by
    by_contra! hy_le60
    exact hy_not_l2 ((hl2_iff y).mpr (Or.inl ⟨hmy.1, hmy.2.1, hy_le60, hy_not_s0⟩))
  have hy60_not_s0 : y - 60 ∉ l1 ++ l4 := by
    intro hsub
    obtain ⟨_, _, _⟩ := hs0_mem (y - 60) hsub
    exact hy_not_l2 ((hl2_iff y).mpr (Or.inr ⟨hmy.1, by omega, by omega, hsub⟩))
  exact ⟨hmy.1, hy60, hmy.2.2, hy60_not_s0⟩

/-- Soundness of the period-`30` four-block extension construction: if
`checkExtendable35 m P1 P2 P3 P4 = true`, then
`primeMultipleMissingGraph 3 (m + 30 * k) ⊓ primeMultipleMissingGraph 5 (m + 30 * k)` is
Hamiltonian for every `k : ℕ`. -/
theorem isHamiltonian_of_checkExtendable35 {m : ℕ} {P1 P2 P3 P4 : List ℕ}
    (hcheck : checkExtendable35 m P1 P2 P3 P4 = true) (k : ℕ) :
    (primeMultipleMissingGraph 3 (m + 30 * k) ⊓
      primeMultipleMissingGraph 5 (m + 30 * k)).IsHamiltonian := by
  rw [checkExtendable35_def] at hcheck
  rcases P1 with _ | ⟨a1, t1⟩; · simp at hcheck
  rcases P2 with _ | ⟨a2, t2⟩; · simp at hcheck
  rcases P3 with _ | ⟨a3, t3⟩; · simp at hcheck
  rcases P4 with _ | ⟨a4, t4⟩; · simp at hcheck
  dsimp only at hcheck
  set l1 := a1 :: t1
  set l2 := a2 :: t2
  set l3 := a3 :: t3
  set l4 := a4 :: t4
  simp only [Bool.and_eq_true, beq_iff_eq, nodupBool_eq_true, List.all_eq_true,
    isEvenVertexBool_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, List.elem_eq_contains, List.contains_iff_mem,
    isChainBool_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl2_len, hfull_len⟩, hfull_nd⟩, hfull_mem⟩, hs0_le⟩,
    hrange⟩, hl2_prop⟩, hc1⟩, hc12⟩, hc2⟩, hc2loop⟩, hc23⟩, hc3⟩, hc34⟩, hc4⟩, hc41⟩ := hcheck
  have hl2_len' : l2.length = 30 := hl2_len
  have hfull_len' : (l1 ++ l2 ++ l3 ++ l4).length = m := hfull_len
  have hfull_nd' : (l1 ++ l2 ++ l3 ++ l4).Nodup := hfull_nd
  have hfull_mem' : ∀ x ∈ l1 ++ l2 ++ l3 ++ l4, x ∈ evenVertexSet m := hfull_mem
  have hm33 : 33 ≤ m := by
    have hlen_sum : l1.length + l2.length + l3.length + l4.length = m := by
      simpa only [List.length_append] using hfull_len'
    have h1 : 1 ≤ l1.length := by simp [l1]
    have h3 : 1 ≤ l3.length := by simp [l3]
    have h4 : 1 ≤ l4.length := by simp [l4]
    omega
  have hs0_mem : ∀ x ∈ l1 ++ l4, Even x ∧ 2 ≤ x ∧ x ≤ 60 := fun x hx ↦ by
    have hmem_full : x ∈ l1 ++ l2 ++ l3 ++ l4 := by
      simp only [List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h
    have hmx := (mem_evenVertexSet_iff m x).mp (hfull_mem' x hmem_full)
    exact ⟨hmx.1, hmx.2.1, hs0_le x hx⟩
  have hl2_iff := ext_hl2_iff hfull_mem' hrange hl2_prop
  have hprefix_k := ext_prefix_inv hfull_nd' hs0_mem hl2_iff k
  have hl3_prop := ext_hl3_prop hfull_nd' hfull_mem' hs0_mem hl2_iff
  have hl3_nd : l3.Nodup := by
    have hnd0 := hfull_nd'
    simp only [List.nodup_append] at hnd0
    exact hnd0.1.2.1
  have hl3_map_nd : (l3.map (· + 60 * k)).Nodup := hl3_nd.map (fun u v huv ↦ by omega)
  have hdisj_l3 : ∀ x ∈ l3.map (· + 60 * k), x ∉ l1 ++ iterBlock l2 k ++ l4 := by
    intro x hx hx_pref
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨_, hy60, _, hy_not_s0⟩ := hl3_prop y hy
    rw [hprefix_k.2] at hx_pref
    rcases hx_pref with ⟨_, _, hle⟩ | ⟨_, hmem⟩
    · omega
    · rw [show y + 60 * k - 60 * (k + 1) = y - 60 by omega] at hmem
      exact hy_not_s0 hmem
  have hext_nd : (extendedCycle l1 l2 l3 l4 k).Nodup := by
    rw [extendedCycle_def]
    exact nodup_append4_middle hprefix_k.1 hl3_map_nd hdisj_l3
  have hext_len : (extendedCycle l1 l2 l3 l4 k).length = m + 30 * k := by
    have hlen_sum : l1.length + l2.length + l3.length + l4.length = m := by
      simpa only [List.length_append] using hfull_len'
    rw [extendedCycle_def, List.length_append, List.length_append, List.length_append,
      iterBlock_length hl2_len' k, List.length_map]
    omega
  have hext_mem : ∀ x ∈ extendedCycle l1 l2 l3 l4 k, x ∈ evenVertexSet (m + 30 * k) := by
    intro x hx
    rw [extendedCycle_def] at hx
    have hsplit : x ∈ l1 ++ iterBlock l2 k ++ l4 ∨ x ∈ l3.map (· + 60 * k) := by
      simp only [List.mem_append] at hx ⊢
      tauto
    rw [mem_evenVertexSet_iff]
    rcases hsplit with hx_pref | hx_l3
    · rw [hprefix_k.2] at hx_pref
      rcases hx_pref with ⟨he, h2, hle⟩ | ⟨hlt, hmem⟩
      · exact ⟨he, h2, by omega⟩
      · obtain ⟨he60, _, _⟩ := hs0_mem _ hmem
        have hx60_l2 : (x - 60 * (k + 1)) + 60 ∈ l2 := by
          rw [hl2_iff]
          rw [Nat.even_iff] at he60
          exact Or.inr ⟨Nat.even_iff.mpr (by omega), by omega, by omega,
            by simpa [Nat.add_sub_cancel] using hmem⟩
        have hle2m : (x - 60 * (k + 1)) + 60 ≤ 2 * m :=
          ((mem_evenVertexSet_iff m _).mp (hfull_mem' _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hx60_l2))))).2.2
        rw [Nat.even_iff] at he60
        exact ⟨Nat.even_iff.mpr (by omega), by omega, by omega⟩
    · rw [List.mem_map] at hx_l3
      obtain ⟨y, hy, rfl⟩ := hx_l3
      obtain ⟨he, _, _, _⟩ := hl3_prop y hy
      rw [Nat.even_iff] at he
      exact ⟨Nat.even_iff.mpr (by omega), by omega, by omega⟩
  have hext_chain :
      (extendedCycle l1 l2 l3 l4 k).IsChain (fun u v ↦ g35AdjBool u v = true) := by
    rw [extendedCycle_def]
    refine ((hc1.append (iterBlock_isChain hc2 hc2loop k) ?_).append ?_ ?_).append hc4 ?_
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a1 t1)] at hx
      rw [List.head?_eq_some_head (iterBlock_ne_nil k)] at hy
      cases hx; cases hy
      rwa [iterBlock_head k]
    · rw [List.isChain_map]
      exact hc3.imp fun _ _ h ↦ g35AdjBool_add_sixty h k
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (iterBlock_ne_nil k)] at hx
      rw [List.getLast?_eq_some_getLast (iterBlock_ne_nil k)] at hx
      rw [List.head?_eq_some_head (by simp)] at hy
      cases hx; cases hy
      rw [iterBlock_getLast k, List.head_map, List.head_cons]
      exact g35AdjBool_add_sixty hc23 k
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      rw [List.getLast?_eq_some_getLast (by simp)] at hx
      rw [List.head?_eq_some_head (List.cons_ne_nil a4 t4)] at hy
      cases hx; cases hy
      rw [List.getLast_map (by simp)]
      exact g35AdjBool_add_left_of_strongAdj35Bool hc34 k
  have hext_close :
      g35AdjBool ((extendedCycle l1 l2 l3 l4 k)[m + 30 * k - 1]'(by omega))
        ((extendedCycle l1 l2 l3 l4 k)[0]'(by omega)) = true := by
    have hext_ne : extendedCycle l1 l2 l3 l4 k ≠ [] := by
      rw [extendedCycle_def]
      simp [l4]
    have hlast_eq : (extendedCycle l1 l2 l3 l4 k)[m + 30 * k - 1]'(by omega) =
        l4.getLast (List.cons_ne_nil a4 t4) := by
      have hl := List.getLast_eq_getElem hext_ne
      simp only [hext_len] at hl
      rw [← hl]
      exact List.getLast_append_of_ne_nil hext_ne (List.cons_ne_nil a4 t4)
    have hhead_eq : (extendedCycle l1 l2 l3 l4 k)[0]'(by omega) = a1 := by
      have hh := List.head_eq_getElem hext_ne
      rw [← hh]
      rfl
    rw [hlast_eq, hhead_eq]
    exact hc41
  exact isHamiltonian_of_list (by omega) (extendedCycle l1 l2 l3 l4 k)
    hext_len hext_nd hext_mem hext_chain hext_close

end Period30Extension

section ErrataAndConcreteWitnesses

/-- Vertices `56` and `54` are not adjacent in `G(3, 5, 28)` because `(56 + 54) / 2 = 55 = 5 * 11`
is a non-trivial multiple of `5`. -/
theorem not_adj_g35_56_54 :
    ¬ (primeMultipleMissingGraph 3 28 ⊓ primeMultipleMissingGraph 5 28).Adj
      ⟨56, by decide⟩ ⟨54, by decide⟩ := by
  decide

/-- Vertices `20` and `30` are not adjacent in `G(3, 5, 30)` because `(20 + 30) / 2 = 25 = 5 * 5`
is a non-trivial multiple of `5`. -/
theorem not_adj_g35_20_30 :
    ¬ (primeMultipleMissingGraph 3 30 ⊓ primeMultipleMissingGraph 5 30).Adj
      ⟨20, by decide⟩ ⟨30, by decide⟩ := by
  decide

/-- The `30`-element `P_2` block with `18` in position `11` instead of `6`. -/
def printedExtP2B48 : List ℕ :=
  [14, 20, 78, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 42, 56, 62, 60,
   58, 48, 70, 64, 54, 68]

/-- Definitional expansion of `printedExtP2B48`. -/
theorem printedExtP2B48_def :
    printedExtP2B48 =
      [14, 20, 78, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 42, 56, 62,
       60, 58, 48, 70, 64, 54, 68] :=
  rfl

/-- Concatenation `[4, 10, 12] ++ printedExtP2B48 ++ P_3 ++ [2, 8, 18]` at `m = 48`. -/
def printedSplitC48 : List ℕ :=
  [4, 10, 12] ++ printedExtP2B48 ++ [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84] ++ [2, 8, 18]

/-- Definitional expansion of `printedSplitC48`. -/
theorem printedSplitC48_def :
    printedSplitC48 =
      [4, 10, 12] ++ printedExtP2B48 ++ [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84] ++
        [2, 8, 18] :=
  rfl

/-- Extended `78`-element sequence `(P_1, P_2, (P_2, P_3) + 60, P_4)` obtained from
`printedExtP2B48` at `m = 48`. -/
def printedExtC78 : List ℕ :=
  [4, 10, 12] ++ printedExtP2B48 ++
    (printedExtP2B48 ++ [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84]).map (· + 60) ++
    [2, 8, 18]

/-- Definitional expansion of `printedExtC78`. -/
theorem printedExtC78_def :
    printedExtC78 =
      [4, 10, 12] ++ printedExtP2B48 ++
        (printedExtP2B48 ++ [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84]).map (· + 60) ++
        [2, 8, 18] :=
  rfl

/-- Substituting `18` for `6` in `printedExtP2B48` omits the vertex `6 ∈ evenVertexSet 48`,
duplicates `18`, and invalidates `printedSplitC48`, the `m = 48` block decomposition, and the
shifted `78`-vertex sequence `printedExtC78`. -/
theorem not_valid_printed_p2_c48_c78 :
    (6 : ℕ) ∈ evenVertexSet 48 ∧
      6 ∉ printedSplitC48 ∧
      ¬ printedSplitC48.Nodup ∧
      checkHamCycle35 48 printedSplitC48 = false ∧
      checkExtendable35 48 [4, 10, 12] printedExtP2B48
        [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84] [2, 8, 18] = false ∧
      checkHamCycle35 78 printedExtC78 = false :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private def smallCycle35 : ℕ → List ℕ
  | 4 => [2, 8, 6, 4]
  | 6 => [2, 8, 6, 4, 10, 12]
  | 8 => [2, 8, 14, 12, 10, 16, 6, 4]
  | 10 => [2, 8, 6, 20, 14, 12, 10, 16, 18, 4]
  | 12 => [2, 8, 6, 20, 14, 12, 22, 16, 18, 4, 10, 24]
  | 14 => [4, 10, 16, 6, 28, 18, 8, 14, 20, 26, 12, 22, 24, 2]
  | 16 => [4, 10, 24, 14, 20, 6, 16, 22, 12, 26, 32, 30, 28, 18, 8, 2]
  | 18 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 34, 24, 2, 8, 18]
  | 20 => [4, 10, 16, 22, 12, 26, 36, 38, 24, 34, 40, 18, 28, 30, 32, 6, 20, 14, 8, 2]
  | 22 => [4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 30, 28, 6, 40, 34, 24, 38, 44, 18, 8, 2]
  | 24 => [4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 30, 28, 6, 40, 46, 48, 34, 24, 38, 44,
           18, 8, 2]
  | 26 => [4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 48,
           46, 52, 6, 8, 2]
  | 28 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 54, 28, 18, 40, 34, 24, 38, 44, 50, 48,
           46, 52, 42, 56, 30, 8, 2]
  | 30 => [4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 54, 28, 18, 40, 34, 24, 38, 44, 50, 56,
           30, 52, 46, 48, 58, 60, 2, 8, 6]
  | 32 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 48,
           46, 52, 42, 56, 62, 60, 58, 64, 54, 8, 2]
  | 34 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 48,
           46, 52, 42, 56, 62, 60, 58, 64, 54, 68, 66, 8, 2]
  | 36 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72,
           46, 52, 42, 56, 62, 60, 58, 48, 70, 64, 54, 68, 66, 8, 2]
  | 38 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72,
           46, 52, 42, 56, 62, 60, 58, 64, 54, 68, 74, 48, 70, 76, 66, 8, 2]
  | 40 => [4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72,
           46, 52, 42, 56, 62, 60, 58, 48, 70, 64, 54, 68, 74, 80, 78, 76, 66, 8, 2]
  | 42 => [4, 10, 12, 14, 20, 78, 16, 22, 36, 26, 32, 30, 28, 6, 40, 34, 24, 38, 44, 50, 72,
           46, 52, 42, 56, 62, 60, 58, 48, 70, 64, 54, 68, 74, 80, 66, 76, 82, 84, 2, 8, 18]
  | 44 => [4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 54, 28, 18, 40, 34, 24, 38, 44, 50, 48,
           46, 52, 30, 56, 62, 60, 58, 64, 70, 76, 78, 88, 66, 68, 74, 80, 86, 72, 82, 84, 2, 8, 6]
  | _ => []

private def extP2A : List ℕ :=
  [14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 48, 38, 44, 50, 12, 46, 52, 42, 56, 62, 60,
   58, 84, 70, 64, 54, 68]
private def extP2B : List ℕ :=
  [14, 20, 78, 16, 22, 36, 26, 32, 30, 28, 6, 40, 34, 24, 38, 44, 50, 72, 46, 52, 42, 56, 62, 60,
   58, 48, 70, 64, 54, 68]
private def extP2C : List ℕ :=
  [26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 42, 56, 62, 36, 58, 48, 70, 64, 54, 68,
   74, 80, 66, 76, 82, 60]
private def extP2D : List ℕ :=
  [14, 20, 42, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 66, 56, 62, 60,
   58, 48, 70, 64, 54, 68]
private def extP2E : List ℕ :=
  [14, 20, 6, 16, 22, 36, 26, 32, 30, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 42, 56, 62, 60,
   58, 48, 70, 64, 54, 68]
private def extP2F : List ℕ :=
  [14, 20, 42, 16, 22, 36, 26, 32, 66, 28, 18, 40, 34, 24, 38, 44, 50, 72, 46, 52, 30, 56, 62, 60,
   58, 48, 70, 64, 54, 68]

private def extBlocks35 : ℕ → List ℕ × List ℕ × List ℕ × List ℕ
  | 46 => ([4, 10, 24], extP2A, [74, 80, 78, 76, 82, 72, 86, 92, 90, 88, 66], [8, 2])
  | 48 => ([4, 10, 12], extP2B, [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 94, 84], [2, 8, 18])
  | 50 => ([4, 10, 16, 22, 12], extP2C,
      [86, 96, 98, 84, 94, 100, 78, 88, 90, 92], [6, 20, 14, 8, 2])
  | 52 => ([4, 10, 12], extP2B,
      [74, 80, 102, 76, 82, 96, 86, 92, 90, 88, 66, 100, 94, 84, 98, 104], [18, 8, 2])
  | 54 => ([4, 10, 12], extP2B,
      [74, 80, 102, 76, 82, 96, 86, 92, 90, 88, 66, 100, 106, 108, 94, 84, 98, 104], [18, 8, 2])
  | 56 => ([4, 10, 12], extP2D,
      [74, 80, 102, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 108, 106, 112],
      [6, 8, 2])
  | 58 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 114, 88, 78, 100, 94, 84, 98, 104, 110, 108, 106, 112,
       102, 116, 90], [8, 2])
  | 60 => ([4, 10, 12], extP2F,
      [74, 80, 102, 76, 82, 96, 86, 92, 114, 88, 78, 100, 94, 84, 98, 104, 110, 116, 90, 112,
       106, 108, 118, 120], [2, 8, 6])
  | 62 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 108, 106, 112,
       102, 116, 122, 120, 118, 124, 114], [8, 2])
  | 64 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 108, 106, 112,
       102, 116, 122, 120, 118, 124, 114, 128, 126], [8, 2])
  | 66 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 132, 106, 112,
       102, 116, 122, 120, 118, 108, 130, 124, 114, 128, 126], [8, 2])
  | 68 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 132, 106, 112,
       102, 116, 122, 120, 118, 124, 114, 128, 134, 108, 130, 136, 126], [8, 2])
  | 70 => ([4, 10, 12], extP2E,
      [74, 80, 66, 76, 82, 96, 86, 92, 90, 88, 78, 100, 94, 84, 98, 104, 110, 132, 106, 112,
       102, 116, 122, 120, 118, 108, 130, 124, 114, 128, 134, 140, 138, 136, 126], [8, 2])
  | 72 => ([4, 10, 12], extP2B,
      [74, 80, 66, 76, 82, 96, 86, 92, 126, 88, 114, 100, 94, 84, 98, 104, 110, 132, 106, 112,
       102, 116, 122, 120, 118, 108, 130, 124, 90, 128, 134, 140, 138, 136, 142, 144], [2, 8, 18])
  | 74 => ([4, 10, 12], extP2F,
      [74, 80, 102, 76, 82, 96, 86, 92, 114, 88, 78, 100, 94, 84, 98, 104, 110, 108, 106, 112,
       90, 116, 122, 120, 118, 124, 130, 136, 138, 148, 126, 128, 134, 140, 146, 132, 142, 144],
      [2, 8, 6])
  | _ => ([], [], [], [])

private lemma checkSmallCycle35 (m : ℕ)
    (hm : m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 ∨ m = 14 ∨ m = 16 ∨ m = 18 ∨
      m = 20 ∨ m = 22 ∨ m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 32 ∨ m = 34 ∨ m = 36 ∨
      m = 38 ∨ m = 40 ∨ m = 42 ∨ m = 44) :
    checkHamCycle35 m (smallCycle35 m) = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma checkExtBlocks35 (m : ℕ)
    (hm : m = 46 ∨ m = 48 ∨ m = 50 ∨ m = 52 ∨ m = 54 ∨ m = 56 ∨ m = 58 ∨ m = 60 ∨
      m = 62 ∨ m = 64 ∨ m = 66 ∨ m = 68 ∨ m = 70 ∨ m = 72 ∨ m = 74) :
    let b := extBlocks35 m
    checkExtendable35 m b.1 b.2.1 b.2.2.1 b.2.2.2 = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

end ErrataAndConcreteWitnesses

section MainTheorems

/-- For every even `n > 2`, the intersection graph
`G(3, 5, n) = primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n` is Hamiltonian. -/
theorem isHamiltonian_primeMultipleMissingGraph_three_inf_five {n : ℕ}
    (heven : Even n) (hn : 2 < n) :
    (primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n).IsHamiltonian := by
  rw [Nat.even_iff] at heven
  by_cases hlt : n < 46
  · have hm : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨
        n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 36 ∨
        n = 38 ∨ n = 40 ∨ n = 42 ∨ n = 44 := by omega
    exact isHamiltonian_of_checkHamCycle35_eq_true (checkSmallCycle35 n hm)
  · set m := 46 + (n - 46) % 30
    set k := (n - 46) / 30
    have hn_eq : m + 30 * k = n := by omega
    have hm_list : m = 46 ∨ m = 48 ∨ m = 50 ∨ m = 52 ∨ m = 54 ∨ m = 56 ∨ m = 58 ∨ m = 60 ∨
        m = 62 ∨ m = 64 ∨ m = 66 ∨ m = 68 ∨ m = 70 ∨ m = 72 ∨ m = 74 := by omega
    rw [← hn_eq]
    exact isHamiltonian_of_checkExtendable35 (checkExtBlocks35 m hm_list) k

/-- For every `n ≥ 1`, the intersection graph
`G(3, 5, n) = primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n` has a Hamiltonian
path. -/
theorem hasHamiltonianPath_primeMultipleMissingGraph_three_inf_five {n : ℕ} (hn : 1 ≤ n) :
    (primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n).HasHamiltonianPath := by
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    refine ⟨⟨2, by decide⟩, ⟨2, by decide⟩, .nil, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, card_evenVertexSet]
    exact ⟨Walk.IsPath.nil, rfl⟩
  · have hadj :
        (primeMultipleMissingGraph 3 2 ⊓ primeMultipleMissingGraph 5 2).Adj
          ⟨2, by decide⟩ ⟨4, by decide⟩ := by decide
    refine ⟨⟨2, by decide⟩, ⟨4, by decide⟩, .cons hadj .nil, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, card_evenVertexSet]
    refine ⟨?_, rfl⟩
    rw [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_singleton]
    exact ⟨by decide, List.nodup_singleton _⟩
  · by_cases heven : Even n
    · exact (isHamiltonian_primeMultipleMissingGraph_three_inf_five heven hn2).hasHamiltonianPath
    · rw [Nat.even_iff] at heven
      have heven_succ : Even (n + 1) := Nat.even_iff.mpr (by omega)
      have hham :
          (pmmgInter {3, 5} (n + 1)).IsHamiltonian := by
        rw [pmmgInter_pair]
        exact isHamiltonian_primeMultipleMissingGraph_three_inf_five heven_succ (by omega)
      rw [← pmmgInter_pair]
      exact hasHamiltonianPath_of_isHamiltonian_succ
        (fun m ↦ pmmgInterInducedEmb {3, 5} (Nat.le_succ m))
        (fun m v ↦ pmmgInterInducedEmb_apply_val {3, 5} (Nat.le_succ m) v) hn hham

end MainTheorems

end Papers.arxiv_2501_02529
