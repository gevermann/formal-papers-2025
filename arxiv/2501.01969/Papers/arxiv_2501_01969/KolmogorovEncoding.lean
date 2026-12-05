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

public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Computability.Kolmogorov.Incompressibility
public import CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Computability.Kolmogorov.Uncomputability
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Kolmogorov Complexity Encodings and Helper Inequalities

Builds on `CslibFrontier.Computability.Kolmogorov` (`universal`, `condUniversal`,
`selfDelimitingCode`, and Kolmogorov–Levin symmetry of information) to provide canonical
computable encodings of `n`-bit binary strings, `k`-tuples of `n`-bit strings, and finite sets
of `k`-tuples (in particular combinatorial parallelepipeds `U₁ × ⋯ × Uₖ`), together with the
irregularity parameter `i(P)` and basic complexity inequalities used in Section 4 of
*Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`).

## Main definitions

* `Papers.arxiv_2501_01969.K`: plain Kolmogorov complexity `C(x)` under `universal`.
* `Papers.arxiv_2501_01969.Kcond`: conditional Kolmogorov complexity `C(x | y)` under
  `condUniversal y`.
* `Papers.arxiv_2501_01969.condEvaln`: primitive-recursive clocked evaluation for
  `condUniversal`.
* `Papers.arxiv_2501_01969.encStr`: canonical injective encoding of an `n`-bit string.
* `Papers.arxiv_2501_01969.encTuple`: canonical injective encoding of a `k`-tuple of strings.
* `Papers.arxiv_2501_01969.encSet`: canonical injective encoding of a finite set of tuples.
* `Papers.arxiv_2501_01969.parallelepiped`: Cartesian product `U₁ × ⋯ × Uₖ ⊆ ({0,1}ⁿ)ᵏ`.
* `Papers.arxiv_2501_01969.irregularity`: `i(P) = max_{x ∈ P} C(P | x)` (`main.tex:438`).
* `Papers.arxiv_2501_01969.packList`, `unpackListWithRest`, `packNats`, `unpackNatsWithRest`:
  self-delimiting packing/unpacking of fixed-length lists of bitstrings and natural numbers.

## Main results

* `Papers.arxiv_2501_01969.primrec_condEvaln` and
  `Papers.arxiv_2501_01969.exists_mem_condEvaln_iff`: clocked runs of `condUniversal` are
  primitive recursive and complete.
* `Papers.arxiv_2501_01969.Kcond_ge_two_of_ne_zero`: `2 ≤ C(x | y)` whenever `x ≠ 0`.
* `Papers.arxiv_2501_01969.irregularity_ge_two`: `2 ≤ i(P)` for every nonempty `P`.
* `Papers.arxiv_2501_01969.exists_K_tuple_pair_le`: tuple-plus-conditional description bound
  `C(x₁, …, xₖ, z) ≤ ∑ C(xⱼ) + C(z | x₁, …, xₖ) + Oₖ(log)` (`main.tex:532-534`).
* `Papers.arxiv_2501_01969.exists_K_set_le`: `C(P) ≤ i(P) + Oₖ(n)` (`main.tex:453`).
-/

public section

namespace Papers.arxiv_2501_01969

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Denumerable Nat.Partrec

/-! ### Plain and Conditional Kolmogorov Complexity -/

/-- Unconditional plain Kolmogorov complexity `C(x)` under `Cslib`'s universal method. -/
@[expose] noncomputable def K (x : ℕ) : ℕ :=
  universal.complexity x

/-- Conditional plain Kolmogorov complexity `C(x | y)` under `Cslib`'s conditional universal
method (note argument order: `Kcond x y` is the complexity of `x` given `y`). -/
@[expose] noncomputable def Kcond (x y : ℕ) : ℕ :=
  (condUniversal y).complexity x

theorem natCast_K (x : ℕ) : (K x : ℕ∞) = universal.ecomplexity x :=
  natCast_complexity_universal x

theorem natCast_Kcond (x y : ℕ) : (Kcond x y : ℕ∞) = (condUniversal y).ecomplexity x :=
  natCast_complexity_condUniversal y x

/-- Primitive-recursive clocked evaluation for `condUniversal y` on program `q` with fuel `t`. -/
def condEvaln (y : ℕ) (q : List Bool) (t : ℕ) : Option ℕ :=
  Code.evaln t (ofNat Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0))
    (Nat.pair y (encode (decodeSelfDelimiting q).2))

theorem condEvaln_mono {y : ℕ} {q : List Bool} {t₁ t₂ x : ℕ} (ht : t₁ ≤ t₂)
    (hx : x ∈ condEvaln y q t₁) : x ∈ condEvaln y q t₂ :=
  Code.evaln_mono ht hx

theorem exists_mem_condEvaln_iff {y : ℕ} {q : List Bool} {x : ℕ} :
    (∃ t, x ∈ condEvaln y q t) ↔ (condUniversal y).Produces q x := by
  rw [condUniversal_produces_iff, Code.evaln_complete]
  rfl

/-- Clocked runs of `condUniversal` (`condEvaln`) are primitive recursive in `((y, q), t)`. -/
theorem primrec_condEvaln :
    Primrec fun a : (ℕ × List Bool) × ℕ ↦ condEvaln a.1.1 a.1.2 a.2 := by
  have hd := primrec_decodeSelfDelimiting
  have hcode : Primrec fun a : (ℕ × List Bool) × ℕ ↦
      ofNat Code ((decodeSelfDelimiting a.1.2).1.foldr Nat.bit 0) :=
    (Primrec.ofNat Code).comp
      (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp (hd.comp (Primrec.snd.comp Primrec.fst))))
  have harg : Primrec fun a : (ℕ × List Bool) × ℕ ↦
      Nat.pair a.1.1 (encode (decodeSelfDelimiting a.1.2).2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.encode.comp (Primrec.snd.comp (hd.comp (Primrec.snd.comp Primrec.fst))))
  exact (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd hcode) harg)).of_eq
    fun _ ↦ rfl

/-- Any program of length at most `1` decodes its code header to `[]` (hence code `0`), so
under `condUniversal y` it can only output `0`. -/
theorem Kcond_ge_two_of_ne_zero {x : ℕ} (hx : x ≠ 0) (y : ℕ) : 2 ≤ Kcond x y := by
  by_contra hlt
  push Not at hlt
  have he : (condUniversal y).ecomplexity x < (2 : ℕ) := by
    rw [← natCast_Kcond]
    exact_mod_cast hlt
  obtain ⟨q, hqlen, hprod⟩ := ecomplexity_lt_natCast_iff.mp he
  rw [condUniversal_produces_iff] at hprod
  have hfst : (decodeSelfDelimiting q).1 = [] := by
    cases q with
    | nil => rfl
    | cons b q' =>
        cases q' with
        | nil => cases b <;> rfl
        | cons _ _ => simp at hqlen
  rw [hfst] at hprod
  have hcode0 : ofNat Code (([] : List Bool).foldr Nat.bit 0) = Code.zero := by
    rw [List.foldr_nil, Code.ofNatCode_eq]
    unfold Code.ofNatCode
    rfl
  rw [hcode0] at hprod
  have hx0 : x = 0 := by
    change x ∈ Part.some 0 at hprod
    exact Part.mem_some_iff.mp hprod
  exact hx hx0

/-! ### Canonical Computable Encodings of Strings, Tuples, and Finite Sets -/

/-- Canonical encoding of an `n`-bit string `x : Fin n → Bool` as a natural number. -/
def encStr {n : ℕ} (x : Fin n → Bool) : ℕ :=
  encode (List.ofFn x)

theorem encStr_eq_encode_ofFn {n : ℕ} (x : Fin n → Bool) :
    encStr x = encode (List.ofFn x) := by rfl

theorem encStr_injective {n : ℕ} : Function.Injective (encStr (n := n)) :=
  Encodable.encode_injective.comp List.ofFn_injective

/-- Canonical encoding of a `k`-tuple `t : Fin k → (Fin n → Bool)` of `n`-bit strings. -/
def encTuple {k n : ℕ} (t : Fin k → (Fin n → Bool)) : ℕ :=
  encode (List.ofFn fun j : Fin k ↦ List.ofFn (t j))

theorem encTuple_eq_encode_ofFn {k n : ℕ} (t : Fin k → (Fin n → Bool)) :
    encTuple t = encode (List.ofFn fun j : Fin k ↦ List.ofFn (t j)) := by rfl

theorem encTuple_injective {k n : ℕ} : Function.Injective (encTuple (k := k) (n := n)) := by
  intro t₁ t₂ h
  have hlist : (List.ofFn fun j : Fin k ↦ List.ofFn (t₁ j)) =
      (List.ofFn fun j : Fin k ↦ List.ofFn (t₂ j)) :=
    Encodable.encode_injective h
  funext j
  exact List.ofFn_injective (congrFun (List.ofFn_injective hlist) j)

/-- Canonical encoding of a finite set `P` of `k`-tuples of `n`-bit strings, via the sorted
list of encoded tuples. -/
def encSet {k n : ℕ} (P : Finset (Fin k → (Fin n → Bool))) : ℕ :=
  encode ((P.image encTuple).sort (· ≤ ·))

theorem encSet_eq_encode_sort {k n : ℕ} (P : Finset (Fin k → (Fin n → Bool))) :
    encSet P = encode ((P.image encTuple).sort (· ≤ ·)) := by rfl

theorem encSet_injective {k n : ℕ} : Function.Injective (encSet (k := k) (n := n)) := by
  intro P₁ P₂ h
  have hsort : (P₁.image encTuple).sort (· ≤ ·) = (P₂.image encTuple).sort (· ≤ ·) :=
    Encodable.encode_injective h
  have himg : P₁.image encTuple = P₂.image encTuple := by
    ext m
    rw [← Finset.mem_sort (· ≤ ·), hsort, Finset.mem_sort (· ≤ ·)]
  ext t
  constructor
  · intro ht
    have hm : encTuple t ∈ P₂.image encTuple := himg ▸ Finset.mem_image_of_mem encTuple ht
    rcases Finset.mem_image.mp hm with ⟨t', ht', heq⟩
    exact encTuple_injective heq ▸ ht'
  · intro ht
    have hm : encTuple t ∈ P₁.image encTuple := himg.symm ▸ Finset.mem_image_of_mem encTuple ht
    rcases Finset.mem_image.mp hm with ⟨t', ht', heq⟩
    exact encTuple_injective heq ▸ ht'

theorem encSet_ne_zero {k n : ℕ} {P : Finset (Fin k → (Fin n → Bool))} (hP : P.Nonempty) :
    encSet P ≠ 0 := by
  unfold encSet
  have hne : ((P.image encTuple).sort (· ≤ ·)) ≠ [] := by
    intro hemp
    rcases hP with ⟨t, ht⟩
    have hm : encTuple t ∈ (P.image encTuple).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem encTuple ht)
    rw [hemp] at hm
    simp at hm
  cases hL : (P.image encTuple).sort (· ≤ ·) with
  | nil => exact absurd hL hne
  | cons a l =>
      change Nat.succ (Nat.pair (encode a) (encode l)) ≠ 0
      exact Nat.succ_ne_zero _

/-- Combinatorial parallelepiped `U₁ × ⋯ × Uₖ ⊆ ({0,1}ⁿ)ᵏ` (`main.tex:445-446`). -/
@[expose] def parallelepiped {k n : ℕ} (U : Fin k → Finset (Fin n → Bool)) :
    Finset (Fin k → (Fin n → Bool)) :=
  Fintype.piFinset U

theorem mem_parallelepiped {k n : ℕ} {U : Fin k → Finset (Fin n → Bool)}
    {t : Fin k → (Fin n → Bool)} :
    t ∈ parallelepiped U ↔ ∀ j : Fin k, t j ∈ U j :=
  Fintype.mem_piFinset

theorem card_parallelepiped {k n : ℕ} (U : Fin k → Finset (Fin n → Bool)) :
    (parallelepiped U).card = ∏ j : Fin k, (U j).card :=
  Fintype.card_piFinset U

/-- The irregularity parameter `i(P) = max_{x ∈ P} C(P | x)` of a finite set `P` of `k`-tuples
(`main.tex:438`). -/
noncomputable def irregularity {k n : ℕ} (P : Finset (Fin k → (Fin n → Bool))) : ℕ :=
  P.sup fun t ↦ Kcond (encSet P) (encTuple t)

theorem Kcond_le_irregularity {k n : ℕ} {P : Finset (Fin k → (Fin n → Bool))}
    {t : Fin k → (Fin n → Bool)} (ht : t ∈ P) :
    Kcond (encSet P) (encTuple t) ≤ irregularity P :=
  Finset.le_sup (f := fun t ↦ Kcond (encSet P) (encTuple t)) ht

theorem irregularity_le_iff {k n B : ℕ} {P : Finset (Fin k → (Fin n → Bool))} :
    irregularity P ≤ B ↔ ∀ t ∈ P, Kcond (encSet P) (encTuple t) ≤ B := by
  simp [irregularity]

theorem irregularity_ge_two {k n : ℕ} {P : Finset (Fin k → (Fin n → Bool))} (hP : P.Nonempty) :
    2 ≤ irregularity P := by
  rcases hP with ⟨t, ht⟩
  exact (Kcond_ge_two_of_ne_zero (encSet_ne_zero ⟨t, ht⟩) (encTuple t)).trans
    (Kcond_le_irregularity ht)

/-- Extract the encoded `j`-th coordinate of the `idx`-th tuple listed in `e = encSet P`. -/
def projElem (e j idx : ℕ) : Option ℕ :=
  (((decode (α := List ℕ) e).getD [])[idx]?).bind fun m ↦
    (((decode (α := List (List Bool)) m).getD [])[j]?).map encode

theorem primrec_projElem : Primrec fun a : (ℕ × ℕ) × ℕ ↦ projElem a.1.1 a.1.2 a.2 := by
  have hgetList : Primrec fun e : ℕ ↦ (decode (α := List ℕ) e).getD [] :=
    (Primrec.option_casesOn Primrec.decode (Primrec.const []) Primrec₂.right).of_eq fun e ↦ by
      cases decode (α := List ℕ) e <;> rfl
  have hgetTuple : Primrec fun m : ℕ ↦ (decode (α := List (List Bool)) m).getD [] :=
    (Primrec.option_casesOn Primrec.decode (Primrec.const []) Primrec₂.right).of_eq fun m ↦ by
      cases decode (α := List (List Bool)) m <;> rfl
  have h1 : Primrec fun a : (ℕ × ℕ) × ℕ ↦ ((decode (α := List ℕ) a.1.1).getD [])[a.2]? :=
    Primrec.list_getElem?.comp (hgetList.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have h2 : Primrec₂ fun (a : (ℕ × ℕ) × ℕ) (m : ℕ) ↦
      (((decode (α := List (List Bool)) m).getD [])[a.1.2]?).map encode := by
    refine Primrec₂.mk ?_
    have hinner : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        ((decode (α := List (List Bool)) p.2).getD [])[p.1.1.2]? :=
      Primrec.list_getElem?.comp (hgetTuple.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hsome : Primrec₂ fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (bs : List Bool) ↦ some (encode bs) :=
      Primrec₂.mk (Primrec.option_some.comp (Primrec.encode.comp Primrec.snd))
    exact (Primrec.option_casesOn hinner (Primrec.const none) hsome).of_eq fun p ↦ by
      cases ((decode (α := List (List Bool)) p.2).getD [])[p.1.1.2]? <;> rfl
  exact Primrec.option_bind h1 h2

theorem exists_projElem_eq_some_iff {k n : ℕ} {U : Fin k → Finset (Fin n → Bool)}
    (hP : (parallelepiped U).Nonempty) (j : Fin k) (u : ℕ) :
    (∃ idx, projElem (encSet (parallelepiped U)) j.val idx = some u) ↔
      ∃ x ∈ U j, encStr x = u := by
  have hdecSet : (decode (α := List ℕ) (encSet (parallelepiped U))).getD [] =
      ((parallelepiped U).image encTuple).sort (· ≤ ·) := by
    simp [encSet]
  constructor
  · rintro ⟨idx, hidx⟩
    simp only [projElem, hdecSet] at hidx
    obtain ⟨m, hmget, hm⟩ := Option.bind_eq_some_iff.mp hidx
    have hmem : m ∈ (parallelepiped U).image encTuple :=
      (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? hmget)
    rcases Finset.mem_image.mp hmem with ⟨t, ht, rfl⟩
    have hdecTup : (decode (α := List (List Bool)) (encTuple t)).getD [] =
        List.ofFn fun j' : Fin k ↦ List.ofFn (t j') := by
      simp [encTuple]
    rw [hdecTup] at hm
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hbs_eq : bs = List.ofFn (t j) := by
      have : (List.ofFn fun j' : Fin k ↦ List.ofFn (t j'))[j.val]? = some (List.ofFn (t j)) := by
        simp [j.isLt]
      exact Option.some.inj (hbs.symm.trans this)
    subst hbs_eq
    exact ⟨t j, mem_parallelepiped.mp ht j, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hP with ⟨t₀, ht₀⟩
    let t : Fin k → (Fin n → Bool) := Function.update t₀ j x
    have ht : t ∈ parallelepiped U := by
      rw [mem_parallelepiped]
      intro j'
      by_cases hjj : j' = j
      · subst hjj; simpa [t] using hx
      · simpa [t, hjj] using mem_parallelepiped.mp ht₀ j'
    have hm : encTuple t ∈ ((parallelepiped U).image encTuple).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem encTuple ht)
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hm
    refine ⟨idx, ?_⟩
    simp only [projElem, hdecSet, List.getElem?_eq_getElem hidx_lt, hget, Option.bind_some]
    have hdecTup : (decode (α := List (List Bool)) (encTuple t)).getD [] =
        List.ofFn fun j' : Fin k ↦ List.ofFn (t j') := by
      simp [encTuple]
    rw [hdecTup]
    simp [j.isLt, t, encStr]

/-! ### Self-Delimiting Packing of Multiple Bitstrings -/

/-- Pack a list of bitstrings by prefixing each element with its self-delimiting code. -/
def packList : List (List Bool) → List Bool
  | [] => []
  | p :: ps => selfDelimitingCode p ++ packList ps

/-- Unpack `m` self-delimiting bitstrings from the front of `q`, returning the list of unpacked
bitstrings together with the remaining suffix. -/
def unpackListWithRest : ℕ → List Bool → List (List Bool) × List Bool
  | 0, q => ([], q)
  | m + 1, q =>
      let d := decodeSelfDelimiting q
      let r := unpackListWithRest m d.2
      (d.1 :: r.1, r.2)

theorem unpackListWithRest_packList (ps : List (List Bool)) (rest : List Bool) :
    unpackListWithRest ps.length (packList ps ++ rest) = (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.length_cons, packList, List.append_assoc, unpackListWithRest,
        decodeSelfDelimiting_selfDelimitingCode_append, ih]

theorem length_packList (ps : List (List Bool)) :
    (packList ps).length = (ps.map fun p ↦ p.length + (2 * p.length.size + 1)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [packList, List.length_append, length_selfDelimitingCode, List.map_cons,
        List.sum_cons, ih]

theorem primrec₂_unpackListWithRest : Primrec₂ unpackListWithRest := by
  have hd := primrec_decodeSelfDelimiting
  let step : List (List Bool) × List Bool → List (List Bool) × List Bool :=
    fun st ↦ let d := decodeSelfDelimiting st.2; (d.1 :: st.1, d.2)
  have hstep : Primrec step :=
    Primrec.pair
      (Primrec.list_cons.comp (Primrec.fst.comp (hd.comp Primrec.snd)) Primrec.fst)
      (Primrec.snd.comp (hd.comp Primrec.snd))
  let iter : ℕ → List Bool → List (List Bool) × List Bool :=
    fun m q ↦ Nat.rec ([], q) (fun _ st ↦ step st) m
  have hiter' : Primrec₂ fun (q : List Bool) (m : ℕ) ↦ iter m q :=
    Primrec.nat_rec (f := fun q : List Bool ↦ (([] : List (List Bool)), q))
      (g := fun (_ : List Bool) (ns : ℕ × (List (List Bool) × List Bool)) ↦ step ns.2)
      (Primrec.pair (Primrec.const []) Primrec.id)
      (Primrec₂.mk (hstep.comp (Primrec.snd.comp Primrec.snd)))
  have hiter : Primrec₂ iter := hiter'.swap
  have hiter_step : ∀ (n : ℕ) (r : List Bool),
      iter (n + 1) r =
        ((iter n (decodeSelfDelimiting r).2).1 ++ [(decodeSelfDelimiting r).1],
          (iter n (decodeSelfDelimiting r).2).2) := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ihn =>
        intro r
        change step (iter (n + 1) r) = _
        rw [ihn r]
        rfl
  have hiter_eq : ∀ m q,
      iter m q = ((unpackListWithRest m q).1.reverse, (unpackListWithRest m q).2) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih =>
        intro q
        rw [hiter_step m q, ih (decodeSelfDelimiting q).2]
        simp [unpackListWithRest]
  refine (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp hiter))
    (Primrec.snd.comp hiter)).of_eq ?_
  rintro ⟨m, q⟩
  simp [hiter_eq m q]

/-- Pack `m` natural numbers as self-delimiting binary representations. -/
def packNats (ns : List ℕ) : List Bool :=
  packList (ns.map Nat.bits)

/-- Unpack `m` natural numbers and the remaining bitstring suffix. -/
def unpackNatsWithRest (m : ℕ) (q : List Bool) : List ℕ × List Bool :=
  let r := unpackListWithRest m q
  (r.1.map fun bs ↦ bs.foldr Nat.bit 0, r.2)

theorem unpackNatsWithRest_packNats (ns : List ℕ) (rest : List Bool) :
    unpackNatsWithRest ns.length (packNats ns ++ rest) = (ns, rest) := by
  unfold unpackNatsWithRest packNats
  rw [← List.length_map Nat.bits, unpackListWithRest_packList]
  simp [List.map_map, Function.comp_def, Nat.foldr_bit_bits]

theorem primrec₂_unpackNatsWithRest : Primrec₂ unpackNatsWithRest :=
  Primrec₂.mk <|
    Primrec.pair
      (Primrec.list_map (Primrec.fst.comp primrec₂_unpackListWithRest)
        (Primrec.list_foldr_nat_bit.comp Primrec.snd).to₂)
      (Primrec.snd.comp primrec₂_unpackListWithRest)

theorem length_packNats (ns : List ℕ) :
    (packNats ns).length = (ns.map fun n ↦ n.size + (2 * n.size.size + 1)).sum := by
  unfold packNats
  rw [length_packList, List.map_map]
  simp [Function.comp_def, Nat.size_eq_bits_len]

/-! ### Standard Complexity Bounds -/

/-- `C(x) ≤ n + O(1)` for every `n`-bit string `x : Fin n → Bool` (`main.tex:453`). -/
theorem exists_K_str_le : ∃ c : ℕ, ∀ {n : ℕ} (x : Fin n → Bool), K (encStr x) ≤ n + c := by
  obtain ⟨c, hc⟩ := exists_complexity_universal_le_length_add (g := encode (α := List Bool))
    Computable.encode
  refine ⟨c, fun {n} x ↦ ?_⟩
  simpa [K, encStr] using hc (List.ofFn x)

/-- Chop a list of length `k * n` into `k` consecutive chunks of length `n`. -/
private def chopChunks (k : ℕ) (bs : List Bool) : List (List Bool) :=
  let n := bs.length / k
  (List.range k).map fun j ↦ (bs.drop (j * n)).take n

private theorem primrec_chopChunks (k : ℕ) : Primrec (chopChunks k) := by
  have hn : Primrec fun bs : List Bool ↦ bs.length / k :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const k)
  exact Primrec.list_map (Primrec.const (List.range k))
    (Primrec₂.mk <| Primrec.list_take.comp (hn.comp Primrec.fst)
      (Primrec.list_drop.comp
        (Primrec.nat_mul.comp Primrec.snd (hn.comp Primrec.fst)) Primrec.fst))

private theorem length_flatten_ofFn_eq {k n : ℕ} (f : Fin k → List Bool)
    (hf : ∀ j : Fin k, (f j).length = n) :
    (List.ofFn f).flatten.length = k * n := by
  rw [List.length_flatten, List.map_ofFn]
  have hconst : List.ofFn (List.length ∘ f) = List.replicate k n := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      simp [Function.comp_def, hf ⟨i, by simpa using hi₁⟩]
  rw [hconst, List.sum_replicate, smul_eq_mul]

private theorem chopChunks_flatten {k n : ℕ} (hk : 0 < k) (f : Fin k → List Bool)
    (hf : ∀ j : Fin k, (f j).length = n) :
    chopChunks k (List.ofFn f).flatten = List.ofFn f := by
  have hlen := length_flatten_ofFn_eq f hf
  have hdiv : (List.ofFn f).flatten.length / k = n := by
    rw [hlen, Nat.mul_div_right n hk]
  apply List.ext_getElem
  · simp [chopChunks]
  · intro i hi₁ _
    have hik : i < k := by simpa [chopChunks] using hi₁
    simp only [chopChunks, hdiv, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hsplit : (List.ofFn f).flatten =
        ((List.ofFn f).take i).flatten ++ f ⟨i, hik⟩ ++ ((List.ofFn f).drop (i + 1)).flatten := by
      have h1 := (List.take_append_drop i (List.ofFn f)).symm
      have hdrop : (List.ofFn f).drop i = f ⟨i, hik⟩ :: (List.ofFn f).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hik)]
        simp
      rw [hdrop] at h1
      conv_lhs => rw [h1]
      simp [List.flatten_append, List.append_assoc]
    have hpre_len : ((List.ofFn f).take i).flatten.length = i * n := by
      rw [List.length_flatten]
      have hmap : ((List.ofFn f).take i).map List.length = List.replicate i n := by
        apply List.ext_getElem
        · simp [Nat.le_of_lt hik]
        · intro j hj₁ _
          have hji : j < i := by simpa [Nat.le_of_lt hik] using hj₁
          simp [hf ⟨j, lt_trans hji hik⟩]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    rw [hsplit, List.append_assoc, List.drop_left' hpre_len,
      List.take_left' (hf ⟨i, hik⟩)]

/-- `C(t) ≤ k * n + O_k(1)` for every `k`-tuple `t` of `n`-bit strings (`main.tex:453`). -/
theorem exists_K_tuple_le {k : ℕ} (hk : 0 < k) :
    ∃ c : ℕ, ∀ {n : ℕ} (t : Fin k → (Fin n → Bool)), K (encTuple t) ≤ k * n + c := by
  have hg : Computable fun bs : List Bool ↦ encode (chopChunks k bs) :=
    (Primrec.encode.comp (primrec_chopChunks k)).to_comp
  obtain ⟨c, hc⟩ := exists_complexity_universal_le_length_add hg
  refine ⟨c, fun {n} t ↦ ?_⟩
  let f : Fin k → List Bool := fun j ↦ List.ofFn (t j)
  have hf : ∀ j : Fin k, (f j).length = n := fun j ↦ by simp [f]
  have hbs : chopChunks k (List.ofFn f).flatten = List.ofFn f := chopChunks_flatten hk f hf
  have hlen : (List.ofFn f).flatten.length = k * n := length_flatten_ofFn_eq f hf
  have hbound := hc (List.ofFn f).flatten
  rw [hbs, hlen] at hbound
  exact hbound

/-- Swapping the order of a pair changes `K` by at most an additive constant. -/
theorem exists_K_pair_swap : ∃ c : ℕ, ∀ x y : ℕ, K (Nat.pair x y) ≤ K (Nat.pair y x) + c := by
  obtain ⟨c, hc⟩ := exists_complexity_universal_comp_le
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair)).to_comp
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [K] using hc (Nat.pair y x)

/-- Extracting the first component of a pair increases `K` by at most a constant. -/
theorem exists_K_fst_le : ∃ c : ℕ, ∀ x y : ℕ, K x ≤ K (Nat.pair x y) + c := by
  obtain ⟨c, hc⟩ := exists_complexity_universal_comp_le (Primrec.fst.comp Primrec.unpair).to_comp
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [K] using hc (Nat.pair x y)

/-- Extracting the second component of a pair increases `K` by at most a constant. -/
theorem exists_K_snd_le : ∃ c : ℕ, ∀ x y : ℕ, K y ≤ K (Nat.pair x y) + c := by
  obtain ⟨c, hc⟩ := exists_complexity_universal_comp_le (Primrec.snd.comp Primrec.unpair).to_comp
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [K] using hc (Nat.pair x y)

/-- `C(P) ≤ i(P) + k * n + 2 * (k * n + c₀).size + O_k(1)` for every nonempty `P`
(`main.tex:453`). -/
theorem exists_K_set_le {k : ℕ} (hk : 0 < k) :
    ∃ c : ℕ, ∀ {n : ℕ} {P : Finset (Fin k → (Fin n → Bool))}, P.Nonempty →
      K (encSet P) ≤ irregularity P + k * n + 2 * (k * n + c).size + c := by
  obtain ⟨c₁, h₁⟩ := exists_K_tuple_le hk
  obtain ⟨c₂, h₂⟩ := exists_complexity_universal_pair_le
  obtain ⟨c₃, h₃⟩ := exists_K_snd_le
  refine ⟨c₁ + c₂ + c₃, fun {n} {P} ⟨t, ht⟩ ↦ ?_⟩
  have hA := h₃ (encTuple t) (encSet P)
  have hB := h₂ (encTuple t) (encSet P)
  have hC := h₁ t
  have hD := Kcond_le_irregularity ht
  have hsize : (universal.complexity (encTuple t)).size ≤ (k * n + (c₁ + c₂ + c₃)).size :=
    Nat.size_le_size (by change K (encTuple t) ≤ _; omega)
  change K (encSet P) ≤ _
  change K (Nat.pair (encTuple t) (encSet P)) ≤
    K (encTuple t) + Kcond (encSet P) (encTuple t) +
      2 * (universal.complexity (encTuple t)).size + c₂ at hB
  omega

/-- Evaluate a partial recursive function `F` sequentially on `m` inputs from a list. -/
private def evalSeq (F : List Bool →. ℕ) : ℕ → List (List Bool) →. List ℕ
  | 0, _ => Part.some []
  | m + 1, ps => (F (ps.headD [])).bind fun x ↦ (evalSeq F m ps.tail).map (x :: ·)

private theorem partrec_evalSeq {F : List Bool →. ℕ} (hF : Partrec F) (m : ℕ) :
    Partrec (evalSeq F m) := by
  induction m with
  | zero => exact Computable.partrec (Computable.const [])
  | succ m ih =>
      have hhead : Computable fun ps : List (List Bool) ↦ ps.headD [] :=
        (Primrec.option_casesOn Primrec.list_head? (Primrec.const []) Primrec₂.right).to_comp.of_eq
          fun ps ↦ by cases ps <;> rfl
      have htail : Computable fun ps : List (List Bool) ↦ ps.tail := Primrec.list_tail.to_comp
      refine Partrec.bind (hF.comp hhead) ?_
      refine Partrec.map (ih.comp (htail.comp Computable.fst)) ?_
      exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp.to₂

private theorem mem_evalSeq {F : List Bool →. ℕ} :
    ∀ {m : ℕ} {ps : List (List Bool)} {xs : List ℕ} (hp : ps.length = m) (hx : xs.length = m),
      (∀ i (hi : i < m), xs[i]'(hx ▸ hi) ∈ F (ps[i]'(hp ▸ hi))) →
      xs ∈ evalSeq F m ps
  | 0, [], [], _, _, _ => Part.mem_some []
  | m + 1, p :: ps, x :: xs, hp, hx, hall => by
      simp only [evalSeq, List.headD_cons, List.tail_cons, Part.mem_bind_iff]
      refine ⟨x, hall 0 (Nat.succ_pos m), Part.mem_map (x :: ·) ?_⟩
      exact mem_evalSeq (by simpa using hp) (by simpa using hx)
        (fun i hi ↦ hall (i + 1) (Nat.succ_lt_succ hi))

/-- **Tuple-plus-conditional upper bound** (`main.tex:532-534`):
For fixed `k`, `C(⟨x₁, …, xₖ⟩, z) ≤ ∑ C(xⱼ) + C(z | x₁, …, xₖ) + 2 ∑ size(C(xⱼ)) + O_k(1)`. -/
theorem exists_K_tuple_pair_le (k : ℕ) :
    ∃ c : ℕ, ∀ {n : ℕ} (t : Fin k → (Fin n → Bool)) (z : ℕ),
      K (Nat.pair (encTuple t) z) ≤
        (∑ j : Fin k, K (encStr (t j))) + Kcond z (encTuple t) +
          2 * (∑ j : Fin k, (K (encStr (t j))).size) + c := by
  obtain ⟨F, hF, hU⟩ := isPartrec_universal
  obtain ⟨G, hG, hC⟩ := isCondPartrec_condUniversal
  have hdecBits : Primrec fun xs : List ℕ ↦
      encode (xs.map fun u ↦ (decode (α := List Bool) u).getD []) :=
    Primrec.encode.comp <|
      Primrec.list_map Primrec.id
        (Primrec₂.mk <|
          (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const [])
            Primrec₂.right).of_eq (fun p ↦ by cases decode (α := List Bool) p.2 <;> rfl))
  let dec : List Bool →. ℕ := fun q ↦
    let ur := unpackListWithRest k q
    (evalSeq F k ur.1).bind fun xs ↦
      let tup := encode (xs.map fun u ↦ (decode (α := List Bool) u).getD [])
      (G tup ur.2).map fun z ↦ Nat.pair tup z
  have hdec : Partrec dec := by
    have hur : Computable fun q : List Bool ↦ unpackListWithRest k q :=
      (primrec₂_unpackListWithRest.comp (Primrec.const k) Primrec.id).to_comp
    refine Partrec.bind ((partrec_evalSeq hF k).comp (Computable.fst.comp hur)) ?_
    have htup : Computable fun a : List Bool × List ℕ ↦
        encode (a.2.map fun u ↦ (decode (α := List Bool) u).getD []) :=
      hdecBits.to_comp.comp Computable.snd
    refine Partrec.map (hG.comp htup (Computable.snd.comp (hur.comp Computable.fst))) ?_
    exact (Primrec₂.natPair.to_comp.comp (htup.comp Computable.fst) Computable.snd).to₂
  obtain ⟨c, hc⟩ := exists_ecomplexity_universal_le_of_partrec hdec
  refine ⟨c + k, fun {n} t z ↦ ?_⟩
  have hprog : ∀ j : Fin k, ∃ p : List Bool, universal.Produces p (encStr (t j)) ∧
      p.length = K (encStr (t j)) := fun j ↦ by
    obtain ⟨p, hp, hlen⟩ :=
      exists_length_eq_ecomplexity (ecomplexity_universal_ne_top (encStr (t j)))
    rw [← natCast_K] at hlen
    exact ⟨p, hp, by exact_mod_cast hlen⟩
  choose ps hps_prod hps_len using hprog
  obtain ⟨q, hq_prod, hq_len⟩ :=
    exists_length_eq_ecomplexity (ecomplexity_condUniversal_ne_top (encTuple t) z)
  rw [← natCast_Kcond] at hq_len
  have hq_len' : q.length = Kcond z (encTuple t) := by exact_mod_cast hq_len
  let prog : List Bool := packList (List.ofFn ps) ++ q
  have hmem : Nat.pair (encTuple t) z ∈ dec prog := by
    simp only [dec, prog]
    have hunp : unpackListWithRest k (packList (List.ofFn ps) ++ q) = (List.ofFn ps, q) := by
      simpa using unpackListWithRest_packList (List.ofFn ps) q
    rw [hunp, Part.mem_bind_iff]
    refine ⟨List.ofFn fun j : Fin k ↦ encStr (t j), ?_, ?_⟩
    · refine mem_evalSeq (by simp) (by simp) fun i hi ↦ ?_
      simp only [List.getElem_ofFn]
      exact (hU (ps ⟨i, hi⟩) (encStr (t ⟨i, hi⟩))).mp (hps_prod ⟨i, hi⟩)
    · have htup_eq : encode ((List.ofFn fun j : Fin k ↦ encStr (t j)).map
          fun u ↦ (decode (α := List Bool) u).getD []) = encTuple t := by
        simp [encStr, encTuple, List.map_ofFn, Function.comp_def]
      rw [htup_eq]
      exact Part.mem_map _ ((hC (encTuple t) q z).mp hq_prod)
  have hbound := hc prog (Nat.pair (encTuple t) z) hmem
  rw [← natCast_K] at hbound
  have hnat : K (Nat.pair (encTuple t) z) ≤ prog.length + c := by exact_mod_cast hbound
  have hproglen : prog.length =
      (∑ j : Fin k, K (encStr (t j))) + 2 * (∑ j : Fin k, (K (encStr (t j))).size) + k +
        Kcond z (encTuple t) := by
    simp only [prog, List.length_append, length_packList, List.map_ofFn, Function.comp_def, hq_len',
      hps_len]
    rw [List.sum_ofFn]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  omega

end Papers.arxiv_2501_01969
