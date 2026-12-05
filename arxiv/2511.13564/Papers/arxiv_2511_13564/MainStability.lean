module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.CaseOneHostile
public import Papers.arxiv_2511_13564.CaseTwoHostile
public import Papers.arxiv_2511_13564.ExtremalSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main $P$-Stability Theorems for Fully Graphic Regions

Completes Section 1 and Section 2.1 of Erdős–Lippner–Nevo–Soukup (`arXiv:2511.13564v1`) under
standard Lean axioms: combines Case I and Case II into the key hostile-configuration lemma
(Lemma 2.6), deduces $11$-witness trail existence (Theorem 2.3), proves a general $(2k -
1)$-witness reconstruction bound
$\partial^{++}(D) \le n^{2k + 1}$, derives $(3n^{13})$-stability of fully graphic simple
regions (Theorem 1.3) and $P$-stability of the maximal fully graphic simple
region (Corollary 1.4), deduces $(n^9)$-stability for fully graphic very simple regions
(Theorem 1.1), and gives a concrete `[Nontrivial]` witness on `Fin 4`.

## Main declarations

* `Papers.arxiv_2511_13564.exists_hostileConfiguration_of_not_witnessTrail`: Lemma 2.6.
* `Papers.arxiv_2511_13564.exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion`:
  Theorem 2.3.
* `Papers.arxiv_2511_13564.partialPP_le_pow_of_witnessTrail_bound`: general $(2k - 1)$-witness
  reconstruction upper bound $\partial^{++}(D) \le n^{2k + 1}$ for $k \ge 1$.
* `Papers.arxiv_2511_13564.partialPP_le_pow_thirteen_of_isFullyGraphic_simpleRegion`,
  `Papers.arxiv_2511_13564.partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion`:
  Theorem 1.3.
* `Papers.arxiv_2511_13564.maximalFullyGraphicSimpleRegion`,
  `Papers.arxiv_2511_13564.isPolyStable_maximalFullyGraphicSimpleRegion`,
  `Papers.arxiv_2511_13564.isPStable_maximalFullyGraphicSimpleRegion`: Corollary 1.4.
* `Papers.arxiv_2511_13564.partialPP_le_pow_nine_of_isFullyGraphic_verySimpleRegion`,
  `Papers.arxiv_2511_13564.maximalFullyGraphicVerySimpleRegion`,
  `Papers.arxiv_2511_13564.isPolyStable_maximalFullyGraphicVerySimpleRegion`,
  `Papers.arxiv_2511_13564.isPStable_maximalFullyGraphicVerySimpleRegion`: Theorem 1.1.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Theorem 1.1 (`\label{tm:old}`, lines 219–225, proof line 485):
  `partialPP_le_pow_nine_of_isFullyGraphic_verySimpleRegion`,
  `maximalFullyGraphicVerySimpleRegion`, `isPolyStable_maximalFullyGraphicVerySimpleRegion`.
* Theorem 1.3 (`\label{tm:main}`, lines 237–239, proof lines 336–355):
  `partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion`.
* Corollary 1.4 (lines 241–248): `maximalFullyGraphicSimpleRegion`,
  `isPolyStable_maximalFullyGraphicSimpleRegion`, `isPStable_maximalFullyGraphicSimpleRegion`.
* Theorem 2.3 (`\label{th:alter}`, lines 331–335):
  `exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion`.
* Lemma 2.6 (`\label{lem:key}`, lines 429–432): `exists_hostileConfiguration_of_not_witnessTrail`.

## Formalization Notes

None. (In the proof of `\label{tm:main}` on line 342 of `p-stable-final.tex`, when
$\Gamma_{G'}(v_i) \ne \Gamma_{G'}(v_j)$ and $v_i v_j$ is an edge with identical remaining
neighborhoods $\Gamma_{G'}(v_i)\setminus\{v_j\} = \Gamma_{G'}(v_j)\setminus\{v_i\}$, no
$2$-step trail $Q = v_i v_m v_j$ exists; instead, the $1$-witness trail $[v_i, v_j]$ directly
decreases degrees to $D$ without passing through $D^*$.)
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Key hostile-configuration lemma (Lemma 2.6) and $11$-witness trail (Theorem 2.3) -/

section KeyAndAlter

/-- Key structural lemma (Lemma 2.6): if `D ∈ simpleRegion n σ c₁ c₂`,
`G ∈ realizations (perturbSeq D p q)`, `G.neighborSet p = G.neighborSet q`, and `G` admits no
`11`-witness trail between `p` and `q`, then there exists `D'' ∈ simpleRegion n σ c₁ c₂` and a
realization `G' ∈ realizations (perturbSeq D'' p q)` having a hostile configuration. -/
theorem exists_hostileConfiguration_of_not_witnessTrail {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q)) (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs) :
    ∃ (D'' : Fin n → ℕ) (G' : SimpleGraph (Fin n)) (K' Y' R' : Finset (Fin n)),
      D'' ∈ simpleRegion n σ c₁ c₂ ∧
      G' ∈ realizations (perturbSeq D'' p q) ∧
      IsHostileConfiguration G' p q K' Y' R' := by
  rcases refined_case_dichotomy hnb hno11 with hRN | ⟨vᵢ, hvᵢK, hRi_adj, _, _⟩
  · obtain ⟨D'', G_m, hD'', hG_m, hhost⟩ :=
      exists_caseOne_terminal_hostile hD hG hnb hno11 hRN
    exact ⟨D'', G_m, _, _, _, hD'', hG_m, hhost⟩
  · obtain ⟨D'', G_m, hD'', hG_m, hhost⟩ :=
      exists_caseTwo_terminal_hostile hD hG hnb hno11 hvᵢK hRi_adj
    exact ⟨D'', G_m, _, _, _, hD'', hG_m, hhost⟩

/-- Witness-trail theorem for fully graphic simple regions (Theorem 2.3): if
`simpleRegion n σ c₁ c₂` is fully graphic, `D ∈ simpleRegion n σ c₁ c₂`,
`G ∈ realizations (perturbSeq D p q)`, and `G.neighborSet p = G.neighborSet q`, then there
exists an `11`-witness trail between `p` and `q` in `G`. -/
theorem exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion {n σ c₁ c₂ : ℕ}
    {D : Fin n → ℕ} (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n}
    {G : SimpleGraph (Fin n)} (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hfg : IsFullyGraphic (simpleRegion n σ c₁ c₂)) :
    ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs := by
  by_contra hno11
  obtain ⟨D'', G', K', Y', R', hD'', hG', hhost⟩ :=
    exists_hostileConfiguration_of_not_witnessTrail hD hG hnb hno11
  exact not_isGraphical_of_isHostileConfiguration hG' hhost ((isFullyGraphic_iff _).mp hfg D'' hD'')

end KeyAndAlter

/-! ### General $(2k - 1)$-witness reconstruction bound -/

section ReconstructionBound

private lemma isWitnessTrail_one_of_adj {V : Type*} {G : SimpleGraph V} {p q : V}
    (hpq : G.Adj p q) : IsWitnessTrail G 1 p q [p, q] := by
  refine (isWitnessTrail_iff G 1 p q [p, q]).mpr ⟨?_, rfl, rfl, ⟨0, rfl⟩, le_rfl⟩
  rw [isAltTrail_iff]
  refine ⟨le_rfl, fun k pr hk ↦ ?_, List.nodup_singleton _⟩
  rcases k with _ | k
  · obtain rfl : (p, q) = pr := Option.some.inj hk
    exact ⟨hpq.ne, by simp [hpq]⟩
  · simp at hk

private lemma flipTrail_two_step_mem_realizations {n : ℕ} {D : Fin n → ℕ} {i j m : Fin n}
    {G' : SimpleGraph (Fin n)} (hij : i ≠ j) (hG' : G' ∈ realizations (perturbSeq D i j))
    (him : G'.Adj i m) (hnjm : ¬ G'.Adj j m) (hnij : ¬ G'.Adj i j) :
    flipTrail G' [i, m, j] ∈ realizations (perturbSeq D j j) := by
  have hmi : m ≠ i := him.ne.symm
  have hmj : m ≠ j := by rintro rfl; exact hnij him
  have hts : ∀ e : Sym2 (Fin n), e ∈ trailEdgeSet [i, m, j] ↔ e = s(i, m) ∨ e = s(m, j) := by
    intro e
    simp only [mem_trailEdgeSet, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨(i, m), Or.inl rfl, rfl⟩; exact ⟨(m, j), Or.inr rfl, rfl⟩]
  rw [mem_realizations_iff] at hG' ⊢
  have hsym : ∀ a b : Fin n, G'.Adj a b ↔ G'.Adj b a := fun a b ↦ G'.adj_comm a b
  have hlo : ∀ a : Fin n, ¬ G'.Adj a a := G'.loopless.irrefl
  intro v
  by_cases hvi : v = i
  · subst hvi
    have hset : (flipTrail G' [v, m, j]).neighborSet v = G'.neighborSet v \ {m} := by
      ext w
      simp only [mem_neighborSet, flipTrail_adj, hts, Set.mem_sdiff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      grind
    rw [hset, Set.ncard_sdiff_singleton_of_mem (him : m ∈ G'.neighborSet v), hG' v,
      perturbSeq_apply_left D hij, perturbSeq_apply_of_ne D hij hij]
    omega
  · by_cases hvj : v = j
    · subst hvj
      have hset : (flipTrail G' [i, m, v]).neighborSet v = insert m (G'.neighborSet v) := by
        ext w
        simp only [mem_neighborSet, flipTrail_adj, hts, Set.mem_insert_iff, Sym2.eq_iff]
        grind
      rw [hset, Set.ncard_insert_of_notMem (hnjm : m ∉ G'.neighborSet v) (Set.toFinite _), hG' v,
        perturbSeq_apply_right D hij, perturbSeq_apply_self D v]
    · by_cases hvm : v = m
      · subst hvm
        have hset : (flipTrail G' [i, v, j]).neighborSet v =
            insert j (G'.neighborSet v \ {i}) := by
          ext w
          simp only [mem_neighborSet, flipTrail_adj, hts, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, Sym2.eq_iff]
          grind
        have hi_mem : i ∈ G'.neighborSet v := him.symm
        have hj_not : j ∉ G'.neighborSet v \ {i} := fun hj ↦ hnjm hj.1.symm
        have hpos : 0 < (G'.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi_mem⟩
        rw [hG' v, perturbSeq_apply_of_ne D hmi hmj] at hpos
        rw [hset, Set.ncard_insert_of_notMem hj_not (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hi_mem, hG' v, perturbSeq_apply_of_ne D hmi hmj,
          perturbSeq_apply_of_ne D hmj hmj]
        omega
      · have hset : (flipTrail G' [i, m, j]).neighborSet v = G'.neighborSet v := by
          ext w
          simp only [mem_neighborSet, flipTrail_adj, hts, Sym2.eq_iff]
          grind
        rw [hset, hG' v, perturbSeq_apply_of_ne D hvi hvj, perturbSeq_apply_of_ne D hvj hvj]

private def encodeStep {n : ℕ} (h2 : 2 ≤ n) (prev x : Fin n) : Fin (n - 1) :=
  if _ : x.1 < prev.1 then ⟨x.1, by omega⟩
  else if _ : prev.1 < x.1 then ⟨x.1 - 1, by omega⟩
  else ⟨0, by omega⟩

private def decodeStep {n : ℕ} (prev : Fin n) (y : Fin (n - 1)) : Fin n :=
  if _ : y.1 < prev.1 then ⟨y.1, by omega⟩ else ⟨y.1 + 1, by omega⟩

private lemma decodeStep_encodeStep {n : ℕ} (h2 : 2 ≤ n) {prev x : Fin n} (hx : x ≠ prev) :
    decodeStep prev (encodeStep h2 prev x) = x := by
  have hxne : x.1 ≠ prev.1 := fun h ↦ hx (Fin.ext h)
  ext
  unfold encodeStep decodeStep
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · simp [hlt]
  · have hnot : ¬ x.1 < prev.1 := by omega
    have hnot2 : ¬ (x.1 - 1) < prev.1 := by omega
    simp [hnot, hgt, hnot2]
    omega

private def encodeTail {n : ℕ} (h2 : 2 ≤ n) (prev : Fin n) : List (Fin n) → List (Fin (n - 1))
  | [] => []
  | x :: xs => encodeStep h2 prev x :: encodeTail h2 x xs

private def decodeTail {n : ℕ} (prev : Fin n) : List (Fin (n - 1)) → List (Fin n)
  | [] => []
  | y :: ys =>
    let x := decodeStep prev y
    x :: decodeTail x ys

private lemma encodeTail_length {n : ℕ} (h2 : 2 ≤ n) (prev : Fin n) (xs : List (Fin n)) :
    (encodeTail h2 prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [encodeTail, ih x]

private lemma decodeTail_encodeTail {n : ℕ} (h2 : 2 ≤ n) :
    ∀ (xs : List (Fin n)) (prev : Fin n),
      (match xs with | [] => True | x :: _ => x ≠ prev) →
      (∀ t : ℕ, (ht : t + 1 < xs.length) → xs[t] ≠ xs[t + 1]) →
      decodeTail prev (encodeTail h2 prev xs) = xs
  | [], _, _, _ => rfl
  | x :: xs, prev, hx, hstep => by
    simp only [encodeTail, decodeTail, decodeStep_encodeStep h2 hx]
    congr 1
    refine decodeTail_encodeTail h2 xs x ?_ fun t ht ↦ hstep (t + 1) (by simp; omega)
    cases xs with
    | nil => trivial
    | cons y ys => exact (hstep 0 (by simp)).symm

private lemma isAltTrail_step_ne {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) (t : ℕ) (ht : t + 1 < vs.length) : vs[t] ≠ vs[t + 1] := by
  have hk : (vs.zip vs.tail)[t]? = some (vs[t], vs[t + 1]) := by
    rw [List.getElem?_eq_getElem (by simp [List.length_zip]; omega)]
    simp [List.getElem_zip, List.getElem_tail]
  exact (h.step hk).1

private lemma list_ofFn_getElem_eq {α : Type*} {l : List α} {m : ℕ} (hm : l.length = m) :
    List.ofFn (fun idx : Fin m ↦ l[idx.1]'(hm ▸ idx.2)) = l := by
  subst hm
  simp

private def CodeA (n k : ℕ) : Type :=
  Σ t : Fin k, Fin n × (Fin (2 * t.1 + 1) → Fin (n - 1))

private def CodeB (n k : ℕ) : Type :=
  Σ t : Fin (k - 1), Fin n × Fin (n - 1) × Fin (n - 1 - 1) × (Fin (2 * t.1 + 2) → Fin (n - 1))

private noncomputable instance instFintypeCodeA (n k : ℕ) : Fintype (CodeA n k) := by
  unfold CodeA; infer_instance

private noncomputable instance instFintypeCodeB (n k : ℕ) : Fintype (CodeB n k) := by
  unfold CodeB; infer_instance

private lemma card_codeA_add_codeB_le {n k : ℕ} (h2 : 2 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (CodeA n k ⊕ CodeB n k) ≤ n ^ (2 * k + 1) := by
  let u := n - 1
  have hu1 : 1 ≤ u := by omega
  have hnu : u + 1 = n := by omega
  have hA : Fintype.card (CodeA n k) = n * ∑ t : Fin k, u ^ (2 * t.1 + 1) := by
    unfold CodeA
    simp [Fintype.card_sigma, Fintype.card_prod, Finset.mul_sum, u]
  have hB : Fintype.card (CodeB n k) =
      n * (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) := by
    unfold CodeB
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    change (∑ t : Fin (k - 1), n * (u * ((u - 1) * u ^ (2 * t.1 + 2)))) =
      n * (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hp : u * u ^ (2 * t.1 + 2) = u ^ (2 * t.1 + 3) := by rw [← pow_succ']
    calc n * (u * ((u - 1) * u ^ (2 * t.1 + 2)))
        = n * (u - 1) * (u * u ^ (2 * t.1 + 2)) := by ring
      _ = n * (u - 1) * u ^ (2 * t.1 + 3) := by rw [hp]
  have hA_split : ∑ t : Fin k, u ^ (2 * t.1 + 1) =
      u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 k', Fin.sum_univ_succ]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_one, Fin.val_succ]
    congr 1
  have hsum_eq : Fintype.card (CodeA n k ⊕ CodeB n k) =
      n * (u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4)) := by
    rw [Fintype.card_sum, hA, hB, hA_split]
    have hcomb : u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) +
        (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) =
        u ^ 1 + u * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) := by
      have hu_add : 1 + (u - 1) = u := by omega
      calc u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) +
            (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3)
          = u ^ 1 + (1 + (u - 1)) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) := by ring
        _ = u ^ 1 + u * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) := by rw [hu_add]
    have hmul_u : u * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) =
        ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← pow_succ']
    calc n * (u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3)) +
          n * (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3)
        = n * (u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3) +
            (u - 1) * ∑ t : Fin (k - 1), u ^ (2 * t.1 + 3)) := by ring
      _ = n * (u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4)) := by rw [hcomb, hmul_u]
  let S : Finset ℕ := insert 1 (Finset.univ.image fun t : Fin (k - 1) ↦ 2 * t.1 + 4)
  have hS_sub : S ⊆ Finset.range (2 * k + 1) := by
    intro j hj
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range] at hj ⊢
    rcases hj with rfl | ⟨t, rfl⟩
    · omega
    · have := t.2; omega
  have hS_sum : u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4) = ∑ j ∈ S, u ^ j := by
    have h1_not : 1 ∉ Finset.univ.image (fun t : Fin (k - 1) ↦ 2 * t.1 + 4) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro t ht; omega
    have hinj : Function.Injective (fun t : Fin (k - 1) ↦ 2 * t.1 + 4) := fun t₁ t₂ h ↦ by
      have heq : 2 * t₁.1 + 4 = 2 * t₂.1 + 4 := h
      exact Fin.ext (by omega)
    rw [Finset.sum_insert h1_not, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  have hbinom : u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4) ≤ n ^ (2 * k) := by
    rw [hS_sum, ← hnu, add_pow]
    calc ∑ j ∈ S, u ^ j
        ≤ ∑ j ∈ S, u ^ j * 1 ^ (2 * k - j) * (2 * k).choose j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp (hS_sub hj)
          have hch : 1 ≤ (2 * k).choose j := Nat.choose_pos (by omega)
          rw [one_pow, mul_one]
          exact Nat.le_mul_of_pos_right _ hch
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1), u ^ j * 1 ^ (2 * k - j) * (2 * k).choose j :=
          Finset.sum_le_sum_of_subset hS_sub
  rw [hsum_eq]
  calc n * (u ^ 1 + ∑ t : Fin (k - 1), u ^ (2 * t.1 + 4)) ≤ n * n ^ (2 * k) :=
        Nat.mul_le_mul_left n hbinom
    _ = n ^ (2 * k + 1) := by rw [← pow_succ']

private def decodeCode {n k : ℕ} (G0 : SimpleGraph (Fin n)) :
    CodeA n k ⊕ CodeB n k → Fin n × Fin n × SimpleGraph (Fin n)
  | Sum.inl ⟨_, (v₀, f)⟩ =>
    let P := v₀ :: decodeTail v₀ (List.ofFn f)
    (P.head (List.cons_ne_nil _ _), P.getLast (List.cons_ne_nil _ _), flipTrail G0 P)
  | Sum.inr ⟨_, (j, i_code, m_code, f)⟩ =>
    let i := decodeStep j i_code
    let m := decodeStep j (decodeStep i_code m_code)
    let P := j :: decodeTail j (List.ofFn f) ++ [j]
    let Gstar := flipTrail G0 P
    (min i j, max i j, flipTrail Gstar [i, m, j])

private lemma exists_target_of_totalPert {n k : ℕ} (h2 : 2 ≤ n) (hk : 1 ≤ k) {D : Fin n → ℕ}
    (hwit : ∀ (p q : Fin n) (G' : SimpleGraph (Fin n)),
      G' ∈ realizations (perturbSeq D p q) → G'.neighborSet p = G'.neighborSet q →
      ∃ vs : List (Fin n), IsWitnessTrail G' (2 * k - 1) p q vs)
    {p q : Fin n} (hpq : p ≤ q) {G' : SimpleGraph (Fin n)}
    (hG' : G' ∈ realizations (perturbSeq D p q)) :
    ∃ y : {G0 : SimpleGraph (Fin n) // G0 ∈ realizations D} × (CodeA n k ⊕ CodeB n k),
      decodeCode y.1.1 y.2 = (p, q, G') := by
  by_cases hcase : G'.neighborSet p = G'.neighborSet q ∨ G'.Adj p q
  · have hex : ∃ vs : List (Fin n), IsWitnessTrail G' (2 * k - 1) p q vs :=
      hcase.elim (fun hnb ↦ hwit p q G' hG' hnb)
        fun hadj ↦ ⟨[p, q], (isWitnessTrail_one_of_adj hadj).mono (by omega)⟩
    obtain ⟨P, hP⟩ := hex
    have hlen2 : 2 ≤ P.length := hP.isAltTrail.length_ge
    have hodd : Odd (P.length - 1) := hP.odd_length
    have hleK : P.length - 1 ≤ 2 * k - 1 := hP.length_le
    have ht : (P.length - 2) / 2 < k := by obtain ⟨r, hm⟩ := hodd; omega
    have hP_len : P.length = 2 * ((P.length - 2) / 2) + 2 := by obtain ⟨r, hm⟩ := hodd; omega
    have hne_nil : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let v₀ := P.head hne_nil
    let ys := encodeTail h2 v₀ P.tail
    have hys_len : ys.length = 2 * ((P.length - 2) / 2) + 1 := by
      rw [encodeTail_length, List.length_tail, hP_len]; omega
    let f : Fin (2 * ((P.length - 2) / 2) + 1) → Fin (n - 1) :=
      fun idx ↦ ys[idx.1]'(by rw [hys_len]; exact idx.2)
    have hP_eq_cons : P = v₀ :: P.tail := (List.cons_head_tail hne_nil).symm
    have hP_rec : v₀ :: decodeTail v₀ (List.ofFn f) = P := by
      rw [list_ofFn_getElem_eq hys_len]
      have htl_len : P.tail.length = P.length - 1 := List.length_tail
      have hstep_tail : ∀ t : ℕ, (ht : t + 1 < P.tail.length) →
          P.tail[t] ≠ P.tail[t + 1] := fun t ht ↦ by
        have h := isAltTrail_step_ne hP.isAltTrail (t + 1) (by omega)
        have hget : ∀ (idx : ℕ) (hidx : idx < P.tail.length),
            P.tail[idx] = P[idx + 1]'(by omega) :=
          fun idx hidx ↦ List.getElem_tail hidx
        rw [hget t (by omega), hget (t + 1) ht]
        exact h
      have hfirst : match P.tail with | [] => True | x :: _ => x ≠ v₀ := by
        cases htl : P.tail with
        | nil => trivial
        | cons y ys =>
          have h := isAltTrail_step_ne hP.isAltTrail 0 (by omega)
          have h0 : P[0] = v₀ := (List.head_eq_getElem_zero hne_nil).symm
          have h1 : P[1] = y := by
            have hget := List.getElem_tail (l := P) (i := 0) (by rw [htl]; simp)
            rw [← hget]
            simp [htl]
          rw [h0, h1] at h
          exact h.symm
      rw [decodeTail_encodeTail h2 P.tail v₀ hfirst hstep_tail, ← hP_eq_cons]
    refine ⟨⟨⟨flipTrail G' P, flipTrail_mem_realizations_of_isWitnessTrail hG' hP⟩,
      Sum.inl ⟨⟨(P.length - 2) / 2, ht⟩, (v₀, f)⟩⟩, ?_⟩
    dsimp only [decodeCode]
    set P' := v₀ :: decodeTail v₀ (List.ofFn f)
    have hhead' : P'.head (List.cons_ne_nil _ _) = p := by
      rw [← Option.some_inj, ← List.head?_eq_some_head, hP_rec]
      exact hP.head?
    have hlast' : P'.getLast (List.cons_ne_nil _ _) = q := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, hP_rec]
      exact hP.getLast?
    have hflip' : flipTrail (flipTrail G' P) P' = G' := by
      rw [hP_rec, flipTrail_flipTrail]
    exact Prod.ext hhead' (Prod.ext hlast' hflip')
  · have hnot_nb : G'.neighborSet p ≠ G'.neighborSet q := fun h ↦ hcase (Or.inl h)
    have hnot_adj : ¬ G'.Adj p q := fun h ↦ hcase (Or.inr h)
    have hpq_ne : p ≠ q := fun h ↦ hnot_nb (by rw [h])
    have hex_m : ∃ i j m : Fin n,
        ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) ∧ G'.Adj i m ∧ ¬ G'.Adj j m := by
      by_contra hnone
      push Not at hnone
      apply hnot_nb
      ext w
      simp only [mem_neighborSet]
      exact ⟨fun hpw ↦ hnone p q w (Or.inl ⟨rfl, rfl⟩) hpw,
        fun hqw ↦ hnone q p w (Or.inr ⟨rfl, rfl⟩) hqw⟩
    obtain ⟨i, j, m, hijm, him, hnjm⟩ := hex_m
    have hij_ne : i ≠ j := by
      rcases hijm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hpq_ne; exact hpq_ne.symm]
    have hnij : ¬ G'.Adj i j := by
      rcases hijm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_adj
      · exact fun h ↦ hnot_adj h.symm
    have hG'_ij : G' ∈ realizations (perturbSeq D i j) := by
      rcases hijm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hG'
      · rwa [perturbSeq_comm]
    have hmi : m ≠ i := him.ne.symm
    have hmj : m ≠ j := by rintro rfl; exact hnij him
    have hcard3 : 3 ≤ n := by
      have hle := Finset.card_le_univ ({i, j, m} : Finset (Fin n))
      rw [Finset.card_insert_of_notMem (by simp [hij_ne, hmi.symm]),
        Finset.card_pair hmj.symm, Fintype.card_fin] at hle
      exact hle
    have h3' : 2 ≤ n - 1 := by omega
    let i_code := encodeStep h2 j i
    let m_code := encodeStep h3' i_code (encodeStep h2 j m)
    have hi_dec : decodeStep j i_code = i := decodeStep_encodeStep h2 hij_ne
    have hm₁_ne : encodeStep h2 j m ≠ i_code := fun heq ↦ hmi (by
      have := congrArg (decodeStep j) heq
      rwa [decodeStep_encodeStep h2 hmj, hi_dec] at this)
    have hm_dec : decodeStep j (decodeStep i_code m_code) = m := by
      rw [decodeStep_encodeStep h3' hm₁_ne, decodeStep_encodeStep h2 hmj]
    let Gstar := flipTrail G' [i, m, j]
    have hGstar : Gstar ∈ realizations (perturbSeq D j j) :=
      flipTrail_two_step_mem_realizations hij_ne hG'_ij him hnjm hnij
    obtain ⟨P, hP⟩ := hwit j j Gstar hGstar rfl
    have hlen2 : 2 ≤ P.length := hP.isAltTrail.length_ge
    have hodd : Odd (P.length - 1) := hP.odd_length
    have hleK : P.length - 1 ≤ 2 * k - 1 := hP.length_le
    have hlen_ne2 : P.length ≠ 2 := fun hlen_eq2 ↦ by
      rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp at hlen_eq2
      have ha : a = j := Option.some.inj hP.head?
      have hb : b = j := Option.some.inj hP.getLast?
      exact isAltTrail_step_ne hP.isAltTrail 0 (by simp) (ha.trans hb.symm)
    have ht : (P.length - 4) / 2 < k - 1 := by obtain ⟨r, hm⟩ := hodd; omega
    have hP_len : P.length = 2 * ((P.length - 4) / 2) + 4 := by obtain ⟨r, hm⟩ := hodd; omega
    have hne_nil : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have htl_ne : P.tail ≠ [] := by
      cases P with
      | nil => simp at hlen2
      | cons _ tl =>
        cases tl with
        | nil => simp at hlen2
        | cons _ _ => exact List.cons_ne_nil _ _
    have hhead : P.head hne_nil = j := by
      have hh := hP.head?
      rw [List.head?_eq_some_head hne_nil] at hh
      exact Option.some.inj hh
    have hlast_tl : P.tail.getLast htl_ne = j := by
      have hl := hP.getLast?
      rw [← List.cons_head_tail hne_nil, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast_cons htl_ne, Option.some.injEq] at hl
      exact hl
    have hP_split : P = j :: (P.tail.dropLast ++ [j]) := by
      conv_lhs => rw [← List.cons_head_tail hne_nil, hhead, ← List.dropLast_append_getLast htl_ne,
        hlast_tl]
    let mid := P.tail.dropLast
    let ys := encodeTail h2 j mid
    have hdl_len : mid.length = P.tail.length - 1 := List.length_dropLast
    have htl_len : P.tail.length = P.length - 1 := List.length_tail
    have hys_len : ys.length = 2 * ((P.length - 4) / 2) + 2 := by
      rw [encodeTail_length, hdl_len, htl_len, hP_len]; omega
    let f : Fin (2 * ((P.length - 4) / 2) + 2) → Fin (n - 1) :=
      fun idx ↦ ys[idx.1]'(by rw [hys_len]; exact idx.2)
    have hP_rec : j :: decodeTail j (List.ofFn f) ++ [j] = P := by
      rw [list_ofFn_getElem_eq hys_len]
      have hstep_mid : ∀ t : ℕ, (ht : t + 1 < mid.length) → mid[t] ≠ mid[t + 1] := fun t ht ↦ by
        have h1 : t + 1 + 1 < P.length := by omega
        have h := isAltTrail_step_ne hP.isAltTrail (t + 1) h1
        have hget : ∀ (idx : ℕ) (hidx : idx < mid.length),
            mid[idx] = P[idx + 1]'(by omega) := fun idx hidx ↦ by
          dsimp [mid]
          rw [List.getElem_dropLast (by omega), List.getElem_tail (by omega)]
        rw [hget t (by omega), hget (t + 1) ht]
        exact h
      have hfirst : match mid with | [] => True | x :: _ => x ≠ j := by
        cases hdl : mid with
        | nil => trivial
        | cons y ys =>
          have h := isAltTrail_step_ne hP.isAltTrail 0 (by omega)
          have hmid_pos : 0 < mid.length := by rw [hdl]; simp
          have hy : P[1] = y := by
            have hget : mid[0] = P.tail[0]'(by omega) := List.getElem_dropLast hmid_pos
            rw [List.getElem_tail (by omega)] at hget
            simp only [hdl, List.getElem_cons_zero] at hget
            exact hget.symm
          have h0 : P[0] = j := (List.head_eq_getElem_zero hne_nil).symm.trans hhead
          rw [h0, hy] at h
          exact h.symm
      rw [decodeTail_encodeTail h2 mid j hfirst hstep_mid, List.cons_append, ← hP_split]
    have hpq_minmax : min i j = p ∧ max i j = q := by
      rcases hijm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨min_eq_left hpq, max_eq_right hpq⟩
      · exact ⟨min_eq_right hpq, max_eq_left hpq⟩
    refine ⟨⟨⟨flipTrail Gstar P, flipTrail_mem_realizations_of_isWitnessTrail hGstar hP⟩,
      Sum.inr ⟨⟨(P.length - 4) / 2, ht⟩, (j, i_code, m_code, f)⟩⟩, ?_⟩
    dsimp only [decodeCode]
    rw [hi_dec, hm_dec, hP_rec, flipTrail_flipTrail, flipTrail_flipTrail,
      hpq_minmax.1, hpq_minmax.2]

/-- General `(2 * k - 1)`-witness reconstruction bound: if `D` is graphical and every realization
`G'` of `perturbSeq D p q` with `G'.neighborSet p = G'.neighborSet q` has a `(2 * k - 1)`-witness
trail between `p` and `q` (`1 ≤ k`), then `partialPP D ≤ (n : ℝ) ^ (2 * k + 1)`. -/
theorem partialPP_le_pow_of_witnessTrail_bound {n k : ℕ} {D : Fin n → ℕ}
    (hD_gr : IsGraphical D) (hk : 1 ≤ k)
    (hwit : ∀ (p q : Fin n) (G' : SimpleGraph (Fin n)),
      G' ∈ realizations (perturbSeq D p q) → G'.neighborSet p = G'.neighborSet q →
      ∃ vs : List (Fin n), IsWitnessTrail G' (2 * k - 1) p q vs) :
    partialPP D ≤ (n : ℝ) ^ (2 * k + 1) := by
  classical
  by_cases h2 : n < 2
  · have hzero : ∀ p q : Fin n, (realizations (perturbSeq D p q)).card = 0 := fun p q ↦ by
      refine card_realizations_eq_zero_of_not_isGraphical fun hgr ↦ ?_
      have hlt := hgr.lt_card p
      rw [perturbSeq_apply, Fintype.card_fin] at hlt
      simp only [↓reduceIte] at hlt
      omega
    rw [partialPP_def]
    simp only [hzero, Nat.cast_zero, zero_div, Finset.sum_const_zero]
    positivity
  have h2' : 2 ≤ n := by omega
  let Pq := {pq : Fin n × Fin n // pq.1 ≤ pq.2}
  let TotalPert :=
    Σ pq : Pq, {G' : SimpleGraph (Fin n) // G' ∈ realizations (perturbSeq D pq.1.1 pq.1.2)}
  let Target := {G0 : SimpleGraph (Fin n) // G0 ∈ realizations D} × (CodeA n k ⊕ CodeB n k)
  let reconstruct : TotalPert → Target := fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨G', hG'⟩⟩ ↦
    Classical.choose (exists_target_of_totalPert h2' hk hwit hpq hG')
  have hinj : Function.Injective reconstruct := fun a b hab ↦ by
    have ha := Classical.choose_spec (exists_target_of_totalPert h2' hk hwit a.1.2 a.2.2)
    have hb := Classical.choose_spec (exists_target_of_totalPert h2' hk hwit b.1.2 b.2.2)
    have hdec := congrArg (fun y : Target ↦ decodeCode y.1.1 y.2) hab
    have heq : (a.1.1.1, a.1.1.2, a.2.1) = (b.1.1.1, b.1.1.2, b.2.1) :=
      ha.symm.trans (hdec.trans hb)
    rcases a with ⟨⟨⟨p₁, q₁⟩, _⟩, ⟨G₁, _⟩⟩
    rcases b with ⟨⟨⟨p₂, q₂⟩, _⟩, ⟨G₂, _⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rfl
  have hcard_le : Fintype.card TotalPert ≤ Fintype.card Target :=
    Fintype.card_le_of_injective reconstruct hinj
  have hcard_pert : Fintype.card TotalPert =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·), (realizations (perturbSeq D p q)).card := by
    unfold TotalPert Pq
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    have hbij : (∑ pq : {pq : Fin n × Fin n // pq.1 ≤ pq.2},
        (realizations (perturbSeq D pq.1.1 pq.1.2)).card) =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin n × Fin n ↦ pq.1 ≤ pq.2),
          (realizations (perturbSeq D pq.1 pq.2)).card := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 ≤ pq.2)]
      exact Finset.sum_equiv
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter]
  have hcard_target : Fintype.card Target ≤ (realizations D).card * n ^ (2 * k + 1) := by
    unfold Target
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (card_codeA_add_codeB_le h2' hk)
  have hnat_bound :
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·), (realizations (perturbSeq D p q)).card) ≤
        (realizations D).card * n ^ (2 * k + 1) :=
    hcard_pert ▸ hcard_le.trans hcard_target
  have hD_pos : (0 : ℝ) < ((realizations D).card : ℝ) := by
    exact_mod_cast card_realizations_pos_of_isGraphical hD_gr
  have hreal_bound :
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·),
        ((realizations (perturbSeq D p q)).card : ℝ)) ≤
        ((realizations D).card : ℝ) * (n : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast hnat_bound
  rw [partialPP_def]
  have hpull : (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·),
      ((realizations (perturbSeq D p q)).card : ℝ) / ((realizations D).card : ℝ)) =
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p ≤ ·),
        ((realizations (perturbSeq D p q)).card : ℝ)) / ((realizations D).card : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hpull, div_le_iff₀ hD_pos]
  linarith

end ReconstructionBound

/-! ### Main $P$-stability theorems (Theorems 1.3, Corollary 1.4, and Theorem 1.1) -/

section MainStabilityTheorems

/-- Sharp `n ^ 13` perturbation-quotient bound for any `D` in a fully graphic simple region. -/
theorem partialPP_le_pow_thirteen_of_isFullyGraphic_simpleRegion {n σ c₁ c₂ : ℕ}
    {D : Fin n → ℕ} (hD : D ∈ simpleRegion n σ c₁ c₂)
    (hfg : IsFullyGraphic (simpleRegion n σ c₁ c₂)) :
    partialPP D ≤ (n : ℝ) ^ 13 := by
  have hD_gr : IsGraphical D := (isFullyGraphic_iff _).mp hfg D hD
  refine partialPP_le_pow_of_witnessTrail_bound (k := 6) hD_gr (by decide) fun p q G' hG' hnb ↦ ?_
  exact exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion hD hG' hnb hfg

/-- Main theorem (Theorem 1.3): if `simpleRegion n σ c₁ c₂` is fully graphic, then every
`D ∈ simpleRegion n σ c₁ c₂` satisfies `partialPP D ≤ 3 * (n : ℝ) ^ 13`. -/
theorem partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion {n σ c₁ c₂ : ℕ}
    {D : Fin n → ℕ} (hD : D ∈ simpleRegion n σ c₁ c₂)
    (hfg : IsFullyGraphic (simpleRegion n σ c₁ c₂)) :
    partialPP D ≤ 3 * (n : ℝ) ^ 13 := by
  have h := partialPP_le_pow_thirteen_of_isFullyGraphic_simpleRegion hD hfg
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 13 := by positivity
  linarith

/-- The maximal fully graphic simple region `\mathbb{D}`: the union over all `(σ, c₁, c₂)` of
fully graphic simple regions `simpleRegion n σ c₁ c₂`. -/
def maximalFullyGraphicSimpleRegion (n : ℕ) : Set (Fin n → ℕ) :=
  ⋃ (σ : ℕ) (c₁ : ℕ) (c₂ : ℕ) (_ : IsFullyGraphic (simpleRegion n σ c₁ c₂)),
    simpleRegion n σ c₁ c₂

/-- Definitional equation for `maximalFullyGraphicSimpleRegion`. -/
theorem maximalFullyGraphicSimpleRegion_def (n : ℕ) :
    maximalFullyGraphicSimpleRegion n =
      ⋃ (σ : ℕ) (c₁ : ℕ) (c₂ : ℕ) (_ : IsFullyGraphic (simpleRegion n σ c₁ c₂)),
        simpleRegion n σ c₁ c₂ := by rfl

/-- Membership characterization for `maximalFullyGraphicSimpleRegion`. -/
@[simp, grind =]
theorem mem_maximalFullyGraphicSimpleRegion_iff {n : ℕ} {d : Fin n → ℕ} :
    d ∈ maximalFullyGraphicSimpleRegion n ↔
      ∃ σ c₁ c₂, IsFullyGraphic (simpleRegion n σ c₁ c₂) ∧ d ∈ simpleRegion n σ c₁ c₂ := by
  simp only [maximalFullyGraphicSimpleRegion_def, Set.mem_iUnion, exists_prop]

/-- Quantitative `3 * n ^ 13`-stability of the maximal fully graphic simple region. -/
theorem isPolyStable_maximalFullyGraphicSimpleRegion :
    IsPolyStable maximalFullyGraphicSimpleRegion (fun n ↦ 3 * (n : ℝ) ^ 13) := by
  rw [isPolyStable_iff]
  intro n d hd _
  obtain ⟨σ, c₁, c₂, hfg, hd_mem⟩ := mem_maximalFullyGraphicSimpleRegion_iff.mp hd
  exact partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion hd_mem hfg

/-- Corollary 1.4: the maximal fully graphic simple region `maximalFullyGraphicSimpleRegion` is
`$P$-stable`. -/
theorem isPStable_maximalFullyGraphicSimpleRegion :
    IsPStable maximalFullyGraphicSimpleRegion := by
  refine IsPolyStable.isPStable (p := Polynomial.C 3 * Polynomial.X ^ 13) ?_
  rw [isPolyStable_iff]
  intro n d hd hgr
  have h := (isPolyStable_iff _ _).mp isPolyStable_maximalFullyGraphicSimpleRegion n d hd hgr
  simpa using h

/-- Theorem 1.1 (very simple region polynomial stability): if `verySimpleRegion n c₁ c₂` is
fully graphic, then every `D ∈ verySimpleRegion n c₁ c₂` satisfies `partialPP D ≤ (n : ℝ) ^ 9`. -/
theorem partialPP_le_pow_nine_of_isFullyGraphic_verySimpleRegion {n c₁ c₂ : ℕ}
    {D : Fin n → ℕ} (hD : D ∈ verySimpleRegion n c₁ c₂)
    (hfg : IsFullyGraphic (verySimpleRegion n c₁ c₂)) :
    partialPP D ≤ (n : ℝ) ^ 9 := by
  have hD_gr : IsGraphical D := (isFullyGraphic_iff _).mp hfg D hD
  refine partialPP_le_pow_of_witnessTrail_bound (k := 4) hD_gr (by decide) fun p q G' hG' hnb ↦ ?_
  exact exists_isWitnessTrail_seven_of_isFullyGraphic_verySimpleRegion hD hG' hnb hfg

/-- The maximal fully graphic very simple region `\mathbb{D}_{\max}`. -/
def maximalFullyGraphicVerySimpleRegion (n : ℕ) : Set (Fin n → ℕ) :=
  ⋃ (c₁ : ℕ) (c₂ : ℕ) (_ : IsFullyGraphic (verySimpleRegion n c₁ c₂)),
    verySimpleRegion n c₁ c₂

/-- Definitional equation for `maximalFullyGraphicVerySimpleRegion`. -/
theorem maximalFullyGraphicVerySimpleRegion_def (n : ℕ) :
    maximalFullyGraphicVerySimpleRegion n =
      ⋃ (c₁ : ℕ) (c₂ : ℕ) (_ : IsFullyGraphic (verySimpleRegion n c₁ c₂)),
        verySimpleRegion n c₁ c₂ := by rfl

/-- Membership characterization for `maximalFullyGraphicVerySimpleRegion`. -/
@[simp, grind =]
theorem mem_maximalFullyGraphicVerySimpleRegion_iff {n : ℕ} {d : Fin n → ℕ} :
    d ∈ maximalFullyGraphicVerySimpleRegion n ↔
      ∃ c₁ c₂, IsFullyGraphic (verySimpleRegion n c₁ c₂) ∧ d ∈ verySimpleRegion n c₁ c₂ := by
  simp only [maximalFullyGraphicVerySimpleRegion_def, Set.mem_iUnion, exists_prop]

/-- Theorem 1.1 for `\mathbb{D}_{\max}`: `maximalFullyGraphicVerySimpleRegion` is `(n ^ 9)`-stable
(and hence `$P$-stable`). -/
theorem isPolyStable_maximalFullyGraphicVerySimpleRegion :
    IsPolyStable maximalFullyGraphicVerySimpleRegion (fun n ↦ (n : ℝ) ^ 9) := by
  rw [isPolyStable_iff]
  intro n d hd _
  obtain ⟨c₁, c₂, hfg, hd_mem⟩ := mem_maximalFullyGraphicVerySimpleRegion_iff.mp hd
  exact partialPP_le_pow_nine_of_isFullyGraphic_verySimpleRegion hd_mem hfg

/-- `$P$-stability` of `maximalFullyGraphicVerySimpleRegion`. -/
theorem isPStable_maximalFullyGraphicVerySimpleRegion :
    IsPStable maximalFullyGraphicVerySimpleRegion := by
  refine IsPolyStable.isPStable (p := Polynomial.X ^ 9) ?_
  rw [isPolyStable_iff]
  intro n d hd hgr
  have h := (isPolyStable_iff _ _).mp isPolyStable_maximalFullyGraphicVerySimpleRegion n d hd hgr
  simpa using h

end MainStabilityTheorems

/-! ### Concrete `[Nontrivial]` witness on `Fin 4` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4` for
`exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion` and
`partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion`: `simpleRegion 4 6 2 1` is
fully graphic, `D = ![2, 2, 1, 1]` lies in `maximalFullyGraphicSimpleRegion 4`,
`partialPP D ≤ 3 * 4 ^ 13`, and the 4-cycle realizing `perturbSeq D 2 3 = ![2, 2, 2, 2]` has
`neighborSet 2 = neighborSet 3` and admits an `11`-witness trail. -/
theorem mainStability_fin4_witness :
    Nontrivial (Fin 4) ∧
      IsFullyGraphic (simpleRegion 4 6 2 1) ∧
      (![2, 2, 1, 1] : Fin 4 → ℕ) ∈ maximalFullyGraphicSimpleRegion 4 ∧
      partialPP (![2, 2, 1, 1] : Fin 4 → ℕ) ≤ 3 * (4 : ℝ) ^ 13 ∧
      ∃ G : SimpleGraph (Fin 4),
        G ∈ realizations (perturbSeq (![2, 2, 1, 1] : Fin 4 → ℕ) 2 3) ∧
        G.neighborSet 2 = G.neighborSet 3 ∧
        ∃ vs : List (Fin 4), IsWitnessTrail G 11 2 3 vs := by
  obtain ⟨hnt, hleg_eq, hmem, _, hfg⟩ := isGraphical_legSeq_fin4_witness
  have hD : (![2, 2, 1, 1] : Fin 4 → ℕ) ∈ simpleRegion 4 6 2 1 := by rwa [← hleg_eq]
  have hpp := partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion hD hfg
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromRel fun i j : Fin 4 ↦ (i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1)
  have hG_adj : ∀ u v : Fin 4, G.Adj u v ↔
      u ≠ v ∧ (((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1)) ∨
        ((v = 2 ∨ v = 3) ∧ (u = 0 ∨ u = 1))) :=
    SimpleGraph.fromRel_adj _
  have hG : G ∈ realizations (perturbSeq (![2, 2, 1, 1] : Fin 4 → ℕ) 2 3) := by
    rw [mem_realizations_iff]
    intro v
    have hset : G.neighborSet v = ↑(Finset.univ.filter (G.Adj v)) := by ext; simp
    rw [hset, Set.ncard_coe_finset, perturbSeq_apply]
    simp_rw [hG_adj]
    fin_cases v <;> decide
  have hnb : G.neighborSet 2 = G.neighborSet 3 := by
    ext v
    simp only [mem_neighborSet, hG_adj]
    fin_cases v <;> decide
  exact ⟨hnt, hfg, mem_maximalFullyGraphicSimpleRegion_iff.mpr ⟨6, 2, 1, hfg, hD⟩, hpp, G, hG,
    hnb, exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion hD hG hnb hfg⟩

end Witnesses

end Papers.arxiv_2511_13564
