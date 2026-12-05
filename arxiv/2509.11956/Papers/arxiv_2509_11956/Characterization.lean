module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Martín Matamala,
   Juan Pablo Peña, "A characterization of locally ordered ternary relations in terms of
   digraphs", arXiv:2509.11956 (arXiv:2509.11956v1), https://arxiv.org/abs/2509.11956. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Order.Interval.Betweenness.Shepperd
public import Papers.arxiv_2509_11956.DuplicatedCycle
public import Papers.arxiv_2509_11956.LocallyOrdered

import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Circular.ZMod

/-!
# Digraph Characterization of Finite Locally Ordered Ternary Relations

Formalization with standard Lean axioms of the digraph and simple-graph characterization of finite
locally ordered ternary relations satisfying **B**, **C**, **D**, **F**, and **2**, maximal cycle
circuits, and sharpness witnesses from Guillermo Gamboa Quintero, Martín Matamala, and Juan Pablo
Peña, *A characterization of locally ordered ternary relations in terms of digraphs*
(`arXiv:2509.11956v1`, `one_line.tex` lines 297–345).

## Main declarations

- `IsEmbeddedCycleOrder`, `IsMaximalCycleCircuit`, `IsEmbeddedCycleOrder.step_valid`,
  `IsEmbeddedCycleOrder.adj_other_valid`, `windingTwoCircuitZMod5`,
  `windingTwoCircuitZMod5_counterexample`: embedded modular cycle orders, maximal cycle circuits,
  and the winding-number-2 counterexample on `ZMod 5`.
- `exists_embeddedCycleOrder_succ`, `exists_isMaximalCycleCircuit`: one-point cycle extension and
  existence of maximal cycle circuits on finite carriers violating **A**.
- `exists_closedSegment_inter_range_eq`, `existsUnique_twin_index`, `twin_between_cycle_of_ne`,
  `isEmbeddedCycleOrder_update`, `twin_unique`, `closedSegment_inter_eq_univ`,
  `isMaximalCycleCircuit_update`, `relIso_induce_standardSubdigraphSet`: twin fiber decomposition
  and explicit isomorphism onto an induced subdigraph of `duplicatedCycleDigraph p`.
- `locallyOrdered_characterization`,
  `bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle`, `intCycleOrder`,
  `not_exists_duplicatedCycle_relIso_intCycle`, `duplicatedCycleFiveVertexWitness`: main finite
  characterization, bidirectional equivalence, infinite counterexample, and 5-vertex witness.

## Source correspondence

- `arXiv:2509.11956v1` (`one_line.tex`, `lines 297–303`):
  `locallyOrdered_characterization`,
  `bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle`.
- `arXiv:2509.11956v1` (`one_line.tex`, `lines 312–340` & `344`): `IsEmbeddedCycleOrder`,
  `IsMaximalCycleCircuit`, `exists_embeddedCycleOrder_succ`, `exists_isMaximalCycleCircuit`,
  `exists_closedSegment_inter_range_eq`, `existsUnique_twin_index`, `isMaximalCycleCircuit_update`,
  `twin_unique`, `closedSegment_inter_eq_univ`, `relIso_induce_standardSubdigraphSet`.

## Formalization Notes

1. In `arXiv:2509.11956v1` (`one_line.tex`, line 312), consecutive triples
   $x_{i-1} x_i x_{i+1} \in \mathcal{B}$ and maximality alone do not imply
   $x_i x_{i+1} x_s \in \mathcal{B}$ (`windingTwoCircuitZMod5_counterexample`); line 344 states the
   intended embedded cycle order condition (`IsEmbeddedCycleOrder`).
2. In `arXiv:2509.11956v1` (`one_line.tex`, line 302), the characterization
   requires a finite carrier $V$ (`not_exists_duplicatedCycle_relIso_intCycle`) and an induced
   subdigraph of $D_{p, p}$.
-/

namespace Papers.arxiv_2509_11956

open Order.Betweenness

@[expose] public section

section EmbeddedCycleOrders

variable {V : Type*} {r : V → V → V → Prop}

/-- An embedded cycle order of length $p \ge 3$ in $r$ is an injective map $x : \mathbb{Z}_p \to V$
pulling $r$ back to `zmodCycleOrder p`. -/
def IsEmbeddedCycleOrder {V : Type*} (r : V → V → V → Prop) {p : ℕ} (x : ZMod p → V) : Prop :=
  3 ≤ p ∧ Function.Injective x ∧ ∀ i j k : ZMod p, r (x i) (x j) (x k) ↔ zmodCycleOrder p i j k
lemma isEmbeddedCycleOrder_def {V : Type*} (r : V → V → V → Prop) {p : ℕ} (x : ZMod p → V) :
    IsEmbeddedCycleOrder r x = (3 ≤ p ∧ Function.Injective x ∧
      ∀ i j k : ZMod p, r (x i) (x j) (x k) ↔ zmodCycleOrder p i j k) := rfl
@[simp, grind =] lemma isEmbeddedCycleOrder_iff {p : ℕ} {x : ZMod p → V} :
    IsEmbeddedCycleOrder r x ↔ 3 ≤ p ∧ Function.Injective x ∧
      ∀ i j k : ZMod p, r (x i) (x j) (x k) ↔ zmodCycleOrder p i j k := Iff.rfl

/-- A maximal cycle circuit of length $p \ge 3$ in $r$ is an embedded cycle order admitting no
external point $a \notin \mathrm{range}(x)$ with $r(x_i, a, x_{i + 1})$. -/
def IsMaximalCycleCircuit {V : Type*} (r : V → V → V → Prop) {p : ℕ} (x : ZMod p → V) : Prop :=
  IsEmbeddedCycleOrder r x ∧ ∀ a ∉ Set.range x, ∀ i : ZMod p, ¬ r (x i) a (x (i + 1))
lemma isMaximalCycleCircuit_def {V : Type*} (r : V → V → V → Prop) {p : ℕ} (x : ZMod p → V) :
    IsMaximalCycleCircuit r x =
      (IsEmbeddedCycleOrder r x ∧ ∀ a ∉ Set.range x, ∀ i : ZMod p, ¬ r (x i) a (x (i + 1))) := rfl
@[simp, grind =] lemma isMaximalCycleCircuit_iff {p : ℕ} {x : ZMod p → V} :
    IsMaximalCycleCircuit r x ↔
      IsEmbeddedCycleOrder r x ∧ ∀ a ∉ Set.range x, ∀ i : ZMod p, ¬ r (x i) a (x (i + 1)) :=
  Iff.rfl

private lemma zmod_add_nat_ne {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) (i : ZMod p) :
    i + (k : ZMod p) ≠ i := fun h ↦ by
  have : NeZero p := ⟨by omega⟩
  have hv := congrArg ZMod.val (add_eq_left.mp h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp, ZMod.val_zero] at hv; omega
private lemma zmod_add_one_ne_self {p : ℕ} (hp : 3 ≤ p) (i : ZMod p) : i + 1 ≠ i := by
  simpa using zmod_add_nat_ne (k := 1) (by omega) (by omega) i
private lemma zmod_sub_one_ne_self {p : ℕ} (hp : 3 ≤ p) (i : ZMod p) : i - 1 ≠ i :=
  fun h ↦ zmod_add_one_ne_self hp (i - 1) (by rw [sub_add_cancel, h])
private lemma zmod_sub_one_ne_add_one {p : ℕ} (hp : 3 ≤ p) (i : ZMod p) : i - 1 ≠ i + 1 :=
  fun h ↦ zmod_add_nat_ne (k := 2) (by omega) (by omega) (i - 1)
    (by rw [show ((2 : ℕ) : ZMod p) = 1 + 1 by norm_num, ← add_assoc, sub_add_cancel, h])
private lemma val_sub_ne {p : ℕ} [NeZero p] {a b : ZMod p} {k : ℕ} (hab : b ≠ a + (k : ZMod p)) :
    (b - a).val ≠ k := fun hk ↦ hab <| by
  have hcast : ((b - a).val : ZMod p) = b - a := ZMod.natCast_zmod_val _
  rw [hk] at hcast; exact eq_add_of_sub_eq' hcast.symm
private lemma zmodCycleOrder_add_nat {p : ℕ} [NeZero p] (a c : ZMod p) {k : ℕ} (hk0 : 0 < k)
    (hkc : k < (c - a).val) : zmodCycleOrder p a (a + (k : ZMod p)) c := by
  have hva : ((a + (k : ZMod p)) - a).val = k := by
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (hkc.trans (ZMod.val_lt _))]
  have hvc : (c - (a + (k : ZMod p))).val = (c - a).val - k := by
    have heq : c - (a + (k : ZMod p)) = ((((c - a).val - k : ℕ)) : ZMod p) := by
      rw [Nat.cast_sub hkc.le, ZMod.natCast_zmod_val]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  rw [← quasimetricBetweenness_cycleDigraph_iff, Digraph.quasimetricBetweenness_iff,
    dist_cycleDigraph, dist_cycleDigraph, dist_cycleDigraph, hva, hvc]
  exact ⟨fun h ↦ by rw [← h, sub_self, ZMod.val_zero] at hva; omega,
    fun h ↦ by rw [h, sub_self, ZMod.val_zero] at hvc; omega, by omega⟩
private lemma zmodCycleOrder_step {p : ℕ} (hp : 3 ≤ p) (i : ZMod p) :
    zmodCycleOrder p (i - 1) i (i + 1) := by
  have : NeZero p := ⟨by omega⟩
  have hv2 : ((i + 1) - (i - 1)).val = 2 := by
    rw [show (i + 1) - (i - 1) = ((2 : ℕ) : ZMod p) by push_cast; ring, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have hz := zmodCycleOrder_add_nat (i - 1) (i + 1) (k := 1) (by omega) (by omega)
  rwa [show (i - 1 + ((1 : ℕ) : ZMod p)) = i by simp] at hz

/-- Every embedded cycle order satisfies consecutive triples $r(x_{i - 1}, x_i, x_{i + 1})$. -/
theorem IsEmbeddedCycleOrder.step_valid {p : ℕ} {x : ZMod p → V} (hx : IsEmbeddedCycleOrder r x)
    (i : ZMod p) : r (x (i - 1)) (x i) (x (i + 1)) :=
  (hx.2.2 _ _ _).mpr (zmodCycleOrder_step hx.1 i)

/-- In an embedded cycle order, for $s \notin \{i, i + 1\}$, both $(x_i, x_{i + 1}, x_s)$ and
$(x_s, x_i, x_{i + 1})$ hold while $(x_{i + 1}, x_i, x_s)$ and $(x_s, x_{i + 1}, x_i)$ fail. -/
theorem IsEmbeddedCycleOrder.adj_other_valid {p : ℕ} {x : ZMod p → V}
    (hx : IsEmbeddedCycleOrder r x) (i s : ZMod p) (hsi : s ≠ i) (hsi1 : s ≠ i + 1) :
    r (x i) (x (i + 1)) (x s) ∧ r (x s) (x i) (x (i + 1)) ∧
      ¬ r (x (i + 1)) (x i) (x s) ∧ ¬ r (x s) (x (i + 1)) (x i) := by
  have : NeZero p := ⟨by have := hx.1; omega⟩
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  have hv0 : (s - i).val ≠ 0 := by simpa using val_sub_ne (k := 0) (by simpa using hsi)
  have hv1 : (s - i).val ≠ 1 := by simpa using val_sub_ne (k := 1) (by simpa using hsi1)
  have h1 : zmodCycleOrder p i (i + 1) s := by
    simpa using zmodCycleOrder_add_nat i s (k := 1) (by omega) (by omega)
  rw [hx.2.2, hx.2.2, hx.2.2, hx.2.2]
  exact ⟨h1, hcyc.isCyclicShift.cyclic_right h1, hcyc.isLeftAsymm h1, hcyc.not_symm_ends h1⟩

/-- Winding-number-2 circuit $i \mapsto 2i$ on `ZMod 5` refuting the implication from consecutive
step triples and maximality to global cycle triples. -/
def windingTwoCircuitZMod5 (i : ZMod 5) : ZMod 5 := 2 * i
lemma windingTwoCircuitZMod5_def : windingTwoCircuitZMod5 = fun i : ZMod 5 ↦ 2 * i := rfl
@[simp, grind =] lemma windingTwoCircuitZMod5_apply (i : ZMod 5) :
    windingTwoCircuitZMod5 i = 2 * i := rfl

/-- On `zmodCycleOrder 5`, `windingTwoCircuitZMod5` is bijective (hence vacuously maximal) and
satisfies all local consecutive triples $(x_{i - 1}, x_i, x_{i + 1})$, yet fails $(x_0, x_1, x_3)$.
-/
theorem windingTwoCircuitZMod5_counterexample :
    IsTripleTotal (zmodCycleOrder 5) ∧ IsRightAsymm (zmodCycleOrder 5) ∧
      IsStrictTriple (zmodCycleOrder 5) ∧ IsFlipOrShift (zmodCycleOrder 5) ∧
      IsInnerRightTrans (zmodCycleOrder 5) ∧ Function.Bijective windingTwoCircuitZMod5 ∧
      (∀ a ∉ Set.range windingTwoCircuitZMod5, ∀ i : ZMod 5,
        ¬ zmodCycleOrder 5 (windingTwoCircuitZMod5 i) a (windingTwoCircuitZMod5 (i + 1))) ∧
      (∀ i : ZMod 5, zmodCycleOrder 5 (windingTwoCircuitZMod5 (i - 1))
        (windingTwoCircuitZMod5 i) (windingTwoCircuitZMod5 (i + 1))) ∧
      ((3 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ 1 ∧
        ¬ zmodCycleOrder 5 (windingTwoCircuitZMod5 0) (windingTwoCircuitZMod5 1)
          (windingTwoCircuitZMod5 3)) := by
  have hc5 := isStrictCycleOrder_zmodCycleOrder 5
  have hinv (u : ZMod 5) : 3 * (2 * u) = u := by
    rw [← mul_assoc, show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
  have hbij : Function.Bijective windingTwoCircuitZMod5 :=
    ⟨fun i j h ↦ by
       have h' := congrArg (3 * ·) h
       simp only [windingTwoCircuitZMod5_apply, hinv] at h'; exact h',
     fun j ↦ ⟨3 * j, by
       simp only [windingTwoCircuitZMod5_apply, ← mul_assoc]
       rw [show (2 * 3 : ZMod 5) = 1 by decide, one_mul]⟩⟩
  refine ⟨hc5.isTripleTotal, hc5.isRightAsymm, hc5.isStrictTriple,
    isFlipOrShift_of_isCyclicShift hc5.isCyclicShift, hc5.isInnerRightTrans, hbij,
    fun a ha ↦ (ha (hbij.2 a)).elim, fun i ↦ ?_, by decide, by decide, ?_⟩
  · rw [zmodCycleOrder_iff]; simp only [windingTwoCircuitZMod5_apply]
    refine ⟨2, 2, 1, by omega, by omega, by omega, by omega, by push_cast; ring,
      by push_cast; ring, ?_⟩
    calc 2 * (i - 1) = 2 * (i + 1) + 1 - 5 := by ring
      _ = 2 * (i + 1) + ((1 : ℕ) : ZMod 5) := by
        rw [show (5 : ZMod 5) = 0 by decide, sub_zero, Nat.cast_one]
  · simp only [windingTwoCircuitZMod5_apply]
    rw [show 2 * (0 : ZMod 5) = 0 by decide, show 2 * (1 : ZMod 5) = 2 by decide,
      show 2 * (3 : ZMod 5) = 1 by decide]
    exact hc5.isRightAsymm ⟨1, 1, 3, by omega, by omega, by omega, by omega,
      by decide, by decide, by decide⟩

end EmbeddedCycleOrders

section CycleExtension

variable {V : Type*} {r : V → V → V → Prop}

private lemma bcdf2_tools (hb : IsTripleTotal r) (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) :
    IsLeftAsymm r ∧ IsInnerMidTrans r ∧ IsInnerLeftTrans r ∧ IsInnerShiftTrans r ∧
      HasUniqueLine r :=
  ⟨isLeftAsymm_of_cdf hc hd hf, isInnerMidTrans_of_bcdf2 hb hc hd hf h2,
    isInnerLeftTrans_of_bcdf2 hb hc hd hf h2, isInnerShiftTrans_of_bcdf2 hb hc hd hf h2,
    hasUniqueLine_of_isTripleTotal_of_isFlipOrShift hb hf⟩

private lemma cyclic_of_not_symm (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) {a b c : V} (habc : r a b c) (hncba : ¬ r c b a) :
    r b c a ∧ r c a b :=
  (symm_or_cyclic_of_cdf hc hd hf habc).elim (fun h ↦ (hncba h.1).elim) (fun h ↦ ⟨h.1, h.2.1⟩)

private lemma isEmbeddedCycleOrder_of_imp {p : ℕ} (hp : 3 ≤ p) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) {x : ZMod p → V} (hinj : Function.Injective x)
    (himp : ∀ ⦃i j k : ZMod p⦄, zmodCycleOrder p i j k → r (x i) (x j) (x k)) :
    IsEmbeddedCycleOrder r x := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨hp, hinj, fun i j k ↦ ⟨fun h ↦ ?_, fun hz ↦ himp hz⟩⟩
  obtain ⟨hij, hjk, hik⟩ := hd.pairwise_ne h
  exact ((isStrictCycleOrder_zmodCycleOrder p).dichotomy (hinj.ne_iff.mp hij) (hinj.ne_iff.mp hjk)
    (hinj.ne_iff.mp hik)).elim (fun hz ↦ hz.1) (fun hzw ↦ (hc.asymm h (himp hzw.1)).elim)

/-- One-point cycle extension: if $x : \mathbb{Z}_p \to V$ is an embedded cycle order under
**B**, **C**, **D**, **F**, and **2** and $a \notin \mathrm{range}(x)$ satisfies
$r(x_{i_0}, a, x_{i_0 + 1})$, then $V$ admits an embedded cycle order of length $p + 1$. -/
theorem exists_embeddedCycleOrder_succ (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsEmbeddedCycleOrder r x) {a : V} (ha : a ∉ Set.range x)
    {i₀ : ZMod p} (hi₀ : r (x i₀) a (x (i₀ + 1))) :
    ∃ x' : ZMod (p + 1) → V, IsEmbeddedCycleOrder r x' := by
  obtain ⟨hc', h3, h2', h3', -⟩ := bcdf2_tools hb hc hd hf h2
  obtain ⟨hp, hinj, hrel⟩ := hx
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
  let rot (u : Fin (m + 1)) : ZMod (m + 1) := (i₀ + 1) + (u.1 : ZMod (m + 1))
  let y (u : Fin (m + 1)) : V := x (rot u)
  have hcast_eq (u : Fin (m + 1)) : ((u.1 : ZMod (m + 1)) : Fin (m + 1)) = u :=
    Fin.ext ((ZMod.val_natCast (m + 1) u.1).trans (Nat.mod_eq_of_lt u.2))
  have hy_inj : Function.Injective y := fun u v huv ↦ by
    have h1 : (u.1 : ZMod (m + 1)) = (v.1 : ZMod (m + 1)) := add_left_cancel (hinj huv)
    exact (hcast_eq u).symm.trans ((congrArg (fun z : ZMod (m + 1) ↦ (z : Fin (m + 1))) h1).trans
      (hcast_eq v))
  have hy_rel {u v w : Fin (m + 1)} :
      r (y u) (y v) (y w) ↔ (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v) := by
    have hadd : zmodCycleOrder (m + 1) (rot u) (rot v) (rot w) ↔
        zmodCycleOrder (m + 1) (u.1 : ZMod (m + 1)) (v.1 : ZMod (m + 1)) (w.1 : ZMod (m + 1)) := by
      simp only [zmodCycleOrder_iff, rot, add_assoc, add_right_inj]
    have hsbtw : sbtw (u.1 : ZMod (m + 1)) (v.1 : ZMod (m + 1)) (w.1 : ZMod (m + 1)) ↔
        sbtw u v w := by
      let fz (a : Fin (m + 1)) : ZMod (m + 1) := a.1
      change sbtw (fz u : Fin (m + 1)) (fz v : Fin (m + 1)) (fz w : Fin (m + 1)) ↔ sbtw u v w
      have hfz (a : Fin (m + 1)) : (fz a : Fin (m + 1)) = a := hcast_eq a
      rw [hfz u, hfz v, hfz w]; exact Iff.rfl
    rw [hrel, hadd, zmodCycleOrder_eq_sbtw (m + 1), hsbtw, Fin.sbtw_iff]
  let u0 : Fin (m + 1) := ⟨0, by omega⟩; let u1 : Fin (m + 1) := ⟨1, by omega⟩
  let ulast : Fin (m + 1) := ⟨m, by omega⟩
  have h0_cast : (1 + (m : ZMod (m + 1))) = 0 := by
    rw [← Nat.cast_one, ← ZMod.natCast_self (m + 1)]; push_cast; ring
  have hlast_a_0 : r (y ulast) a (y u0) := by
    rwa [show y ulast = x i₀ from congrArg x (by
      dsimp [rot, ulast]; rw [add_assoc, h0_cast, add_zero]),
      show y u0 = x (i₀ + 1) from congrArg x (by simp [rot, u0])]
  have hy_1_last_0 : r (y u1) (y ulast) (y u0) := hy_rel.mpr (Or.inr (Or.inr
    ⟨by simp [Fin.lt_def, u0, u1], by simp [Fin.lt_def, u1, ulast]; omega⟩))
  have hy_last_0_1 : r (y ulast) (y u0) (y u1) := hy_rel.mpr (Or.inr (Or.inl
    ⟨by simp [Fin.lt_def, u0, u1], by simp [Fin.lt_def, u1, ulast]; omega⟩))
  have hn_0_a_last : ¬ r (y u0) a (y ulast) := fun h0alast ↦ by
    have h1_last_a := h2.inner_right_trans hy_1_last_0 hlast_a_0
    rcases symm_or_cyclic_of_cdf hc hd hf (h3.inner_mid_trans hy_1_last_0 hlast_a_0) with
      ⟨h0_a_1, -⟩ | ⟨-, h0_1_a, -⟩
    · exact hc.asymm hlast_a_0 (h2.inner_right_trans hy_last_0_1 h0_a_1)
    · exact hc.asymm h1_last_a (h3'.inner_shift_trans h0alast h0_1_a)
  obtain ⟨ha_0_last, h0_last_a⟩ := cyclic_of_not_symm hc hd hf hlast_a_0 hn_0_a_last
  have hstep2 {v : Fin (m + 1)} (hv0 : 0 < v.1) (hvm : v.1 < m) :
      r (y u0) (y v) a ∧ r (y v) a (y u0) ∧ r a (y u0) (y v) := by
    have h1' : u0 < v := by simp [Fin.lt_def, u0, hv0]
    have h2'' : v < ulast := by simp [Fin.lt_def, ulast, hvm]
    have ha0v := h2.inner_right_trans ha_0_last (hy_rel.mpr (Or.inl ⟨h1', h2''⟩))
    have hva0 := h3.inner_mid_trans (hy_rel.mpr (Or.inr (Or.inr ⟨h1', h2''⟩))) hlast_a_0
    exact ⟨(cyclic_of_not_symm hc hd hf ha0v (hc.asymm hva0)).1, hva0, ha0v⟩
  have hstep3 {u : Fin (m + 1)} (hu0 : 0 < u.1) (hum : u.1 < m) :
      r (y u) (y ulast) a ∧ r (y ulast) a (y u) ∧ r a (y u) (y ulast) := by
    have h1' : u0 < u := by simp [Fin.lt_def, u0, hu0]
    have h2'' : u < ulast := by simp [Fin.lt_def, ulast, hum]
    have hulasta := h2.inner_right_trans (hy_rel.mpr (Or.inr (Or.inr ⟨h1', h2''⟩))) hlast_a_0
    have hlastau := h2'.inner_left_trans (hy_rel.mpr (Or.inr (Or.inl ⟨h1', h2''⟩))) hlast_a_0
    exact ⟨hulasta, hlastau, (cyclic_of_not_symm hc hd hf hulasta (hc'.asymm hlastau)).2⟩
  have hstep4 {u v : Fin (m + 1)} (hu0 : 0 < u.1) (huv : u.1 < v.1) (hvm : v.1 < m) :
      r (y u) (y v) a ∧ r (y v) a (y u) ∧ r a (y u) (y v) := by
    have huva := h3'.inner_shift_trans (hstep2 (by omega) hvm).1
      (hy_rel.mpr (Or.inl ⟨by simp [Fin.lt_def, u0, hu0], huv⟩))
    have hauv := h2.inner_right_trans (hstep3 hu0 (by omega)).2.2
      (hy_rel.mpr (Or.inl ⟨huv, by simp [Fin.lt_def, ulast, hvm]⟩))
    exact ⟨huva, (cyclic_of_not_symm hc hd hf huva (hc.asymm hauv)).1, hauv⟩
  let x' (k : Fin (m + 2)) : V := if hk : k.1 < m + 1 then y ⟨k.1, hk⟩ else a
  have hx'_inj : Function.Injective x' := fun i j hij ↦ by
    have := i.2; have := j.2; dsimp only [x'] at hij; split_ifs at hij with hi hj
    exacts [Fin.ext (by simpa using congrArg Fin.val (hy_inj hij)), (ha ⟨_, hij⟩).elim,
      (ha ⟨_, hij.symm⟩).elim, Fin.ext (by omega)]
  have hx'_lt {u v w : Fin (m + 2)} (huv : u < v) (hvw : v < w) :
      r (x' u) (x' v) (x' w) ∧ r (x' v) (x' w) (x' u) ∧ r (x' w) (x' u) (x' v) := by
    have hw_lt := w.2; rw [Fin.lt_def] at huv hvw
    have hu : u.1 < m + 1 := by omega
    have hv : v.1 < m + 1 := by omega
    by_cases hw : w.1 < m + 1
    · simp only [x', hu, hv, hw, ↓reduceDIte]
      exact ⟨hy_rel.mpr (Or.inl ⟨huv, hvw⟩), hy_rel.mpr (Or.inr (Or.inr ⟨huv, hvw⟩)),
        hy_rel.mpr (Or.inr (Or.inl ⟨huv, hvw⟩))⟩
    · simp only [x', hu, hv, hw, ↓reduceDIte]
      rcases Nat.eq_zero_or_pos u.1 with hu0 | hu0
      · rw [show (⟨u.1, hu⟩ : Fin (m + 1)) = u0 from Fin.ext hu0]
        rcases Nat.lt_or_eq_of_le (show v.1 ≤ m by omega) with hvm | hvm
        · exact hstep2 (hu0 ▸ huv) hvm
        · rw [show (⟨v.1, hv⟩ : Fin (m + 1)) = ulast from Fin.ext hvm]
          exact ⟨h0_last_a, hlast_a_0, ha_0_last⟩
      · rcases Nat.lt_or_eq_of_le (show v.1 ≤ m by omega) with hvm | hvm
        · exact hstep4 hu0 huv hvm
        · rw [show (⟨v.1, hv⟩ : Fin (m + 1)) = ulast from Fin.ext hvm]
          exact hstep3 hu0 (show u.1 < m from huv.trans_le (by omega))
  refine ⟨x', isEmbeddedCycleOrder_of_imp (by omega) hc hd hx'_inj fun u v w hz ↦ ?_⟩
  rw [zmodCycleOrder_eq_sbtw (m + 2)] at hz
  rcases Fin.sbtw_iff.mp (hz : sbtw (u : Fin (m + 2)) (v : Fin (m + 2)) (w : Fin (m + 2))) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [(hx'_lt h1 h2).1, (hx'_lt h1 h2).2.2, (hx'_lt h1 h2).2.1]

private lemma exists_embeddedCycleOrder_three (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (hnsymm : ¬ IsSymmetricEnds r) :
    ∃ x : ZMod 3 → V, IsEmbeddedCycleOrder r x := by
  have hcyc : ∃ U : Set V, IsCyclicThreeSet r U := by
    by_contra hno
    exact hnsymm ((isSymmetricEnds_iff_not_exists_isCyclicThreeSet hb hc hd hf).mpr hno)
  obtain ⟨_, a, b, c, hab, hbc, hac, rfl, htr⟩ := hcyc
  have habc : r a b c := (mem_tripleRestriction_iff.mp (htr ▸ Set.mem_insert _ _)).2.2.2
  have hbca : r b c a :=
    (mem_tripleRestriction_iff.mp (htr ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2.2.2
  have hcab : r c a b := (mem_tripleRestriction_iff.mp
    (htr ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).2.2.2
  let x : ZMod 3 → V | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [x] at hij
    all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  have hc3 := isStrictCycleOrder_zmodCycleOrder 3
  have h012 := zmodCycleOrder_three_zero_one_two
  have h120 := hc3.isCyclicShift h012; have h201 := hc3.isCyclicShift h120
  refine ⟨x, isEmbeddedCycleOrder_of_imp le_rfl hc hd hinj fun i j k hz ↦ ?_⟩
  obtain ⟨hij, hjk, hik⟩ := hc3.isStrictTriple hz
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact habc | exact hbca | exact hcab
    | exact (hij rfl).elim | exact (hjk rfl).elim | exact (hik rfl).elim
    | exact (hc3.not_symm_ends h012 hz).elim | exact (hc3.not_symm_ends h120 hz).elim
    | exact (hc3.not_symm_ends h201 hz).elim

private lemma le_natCard_of_isEmbeddedCycleOrder [Finite V] {p : ℕ} {x : ZMod p → V}
    (hx : IsEmbeddedCycleOrder r x) : p ≤ Nat.card V := by
  have : NeZero p := ⟨by have := hx.1; omega⟩
  simpa [Nat.card_zmod] using Nat.card_le_card_of_injective x hx.2.1

/-- On a finite carrier $V$, any ternary relation $r$ satisfying **B**, **C**, **D**, **F**, and
**2** while violating **A** admits a maximal cycle circuit of length $3 \le p \le |V|$. -/
theorem exists_isMaximalCycleCircuit [Finite V] (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    (hnsymm : ¬ IsSymmetricEnds r) :
    ∃ (p : ℕ) (x : ZMod p → V), 3 ≤ p ∧ p ≤ Nat.card V ∧ IsMaximalCycleCircuit r x := by
  classical
  let P (q : ℕ) : Prop := ∃ x : ZMod q → V, IsEmbeddedCycleOrder r x
  obtain ⟨x₃, hx₃⟩ := exists_embeddedCycleOrder_three hb hc hd hf hnsymm
  have h3card : 3 ≤ Nat.card V := le_natCard_of_isEmbeddedCycleOrder hx₃
  obtain ⟨x, hx⟩ : P (Nat.findGreatest P (Nat.card V)) :=
    Nat.findGreatest_spec (P := P) h3card ⟨x₃, hx₃⟩
  refine ⟨Nat.findGreatest P (Nat.card V), x, Nat.le_findGreatest h3card ⟨x₃, hx₃⟩,
    Nat.findGreatest_le _, hx, fun a ha i hi ↦ ?_⟩
  obtain ⟨x', hx'⟩ := exists_embeddedCycleOrder_succ hb hc hd hf h2 hx ha hi
  exact Nat.findGreatest_is_greatest (lt_add_one _) (le_natCard_of_isEmbeddedCycleOrder hx')
    ⟨x', hx'⟩

end CycleExtension

end

public section

section MaximalCircuitStructure

variable {V : Type*} {r : V → V → V → Prop}

private lemma exists_min_closedSegment {p : ℕ} [NeZero p] {s : V → V → V → Prop}
    (hs_left : IsLeftAsymm s) (hs_mid : IsInnerMidTrans s) {x : ZMod p → V}
    (hx_inj : Function.Injective x) {a : V} (ha : a ∉ Set.range x) :
    ∃ j : ZMod p, closedSegment s (x j) a ∩ Set.range x = {x j} := by
  classical
  let S (j : ZMod p) : Finset (ZMod p) := Finset.univ.filter fun m ↦ x m ∈ closedSegment s (x j) a
  obtain ⟨j, -, hjmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ (S j).card)
    Finset.univ_nonempty
  refine ⟨j, Set.Subset.antisymm (fun y ⟨hyseg, m, hxm⟩ ↦ ?_) ?_⟩
  · subst hxm; rcases eq_or_ne m j with rfl | hmj; · exact Set.mem_singleton _
    have hjma := (mem_closedSegment_iff.mp hyseg).resolve_right
      (not_or.mpr ⟨hx_inj.ne hmj, fun h ↦ ha ⟨m, h⟩⟩)
    have hssub : S m ⊂ S j := Finset.ssubset_def.mpr
      ⟨fun t ht ↦ by
         simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
         exact (mem_closedSegment_iff.mp ht).elim
           (fun hmta ↦ Or.inl (hs_mid.inner_mid_trans hjma hmta))
           (fun heq ↦ heq.elim (fun htm ↦ Or.inl (htm ▸ hjma)) (fun hta ↦ (ha ⟨t, hta⟩).elim)),
       fun hs ↦ by
         have hj_in : x j ∈ closedSegment s (x m) a := by simpa [S] using hs (by simp [S])
         exact (mem_closedSegment_iff.mp hj_in).elim (hs_left.asymm hjma)
           (not_or.mpr ⟨hx_inj.ne hmj.symm, fun h ↦ ha ⟨j, h⟩⟩)⟩
    exact ((Finset.card_lt_card hssub).not_ge (hjmin m (Finset.mem_univ m))).elim
  · rintro _ rfl; exact ⟨left_mem_closedSegment _ _ _, j, rfl⟩

private lemma symm_of_not_left (hb : IsTripleTotal r) (hf : IsFlipOrShift r) {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (h1 : ¬ r v u w) (h2 : ¬ r v w u) :
    r u v w ∧ r w v u := by
  have hl := hasUniqueLine_of_isTripleTotal_of_isFlipOrShift hb hf
  exact ⟨(mem_line_iff.mp (hl.mem_line hvw u)).resolve_right (by have := huw.symm; tauto),
    (mem_line_iff.mp (hl.mem_line huv.symm w)).resolve_right (by have := hvw.symm; tauto)⟩

private lemma closedSegment_min_aux (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x) :
    ∃ j k : ZMod p,
      closedSegment r (x j) a ∩ Set.range x = {x j} ∧
      closedSegment r a (x k) ∩ Set.range x = {x k} ∧
      j ≠ k ∧ r (x j) a (x k) ∧ k ≠ j + 1 ∧ k = j + 2 ∧
      (r a (x j) (x (j + 1)) ∧ r (x (j + 1)) (x j) a) ∧
      (r a (x k) (x (j + 1)) ∧ r (x (j + 1)) (x k) a) := by
  have : NeZero p := ⟨by have := hx.1.1; omega⟩
  obtain ⟨hc', h3, h2', h3', hline⟩ := bcdf2_tools hb hc hd hf h2
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  obtain ⟨j, hj⟩ := exists_min_closedSegment hc' h3 hx.1.2.1 ha
  obtain ⟨k, hk'⟩ := exists_min_closedSegment (s := fun u v w ↦ r w v u)
    (fun _ _ _ h ↦ hc.asymm h) (fun _ _ _ _ h1 h2 ↦ h2'.inner_left_trans h1 h2) hx.1.2.1 ha
  have hk : closedSegment r a (x k) ∩ Set.range x = {x k} := by
    rwa [show closedSegment r a (x k) = closedSegment (fun u v w ↦ r w v u) (x k) a by
      ext z; simp only [mem_closedSegment_iff]; tauto]
  have hn_jla {l : ZMod p} (hlj : l ≠ j) : ¬ r (x j) (x l) a := fun h ↦
    hlj (hx.1.2.1 (Set.mem_singleton_iff.mp (hj ▸ ⟨Or.inl h, l, rfl⟩)))
  have hn_alk {l : ZMod p} (hlk : l ≠ k) : ¬ r a (x l) (x k) := fun h ↦
    hlk (hx.1.2.1 (Set.mem_singleton_iff.mp (hk ▸ ⟨Or.inl h, l, rfl⟩)))
  have hjk : j ≠ k := fun h_eq ↦ by
    subst h_eq
    have hjp := zmod_add_one_ne_self hx.1.1 j; have hjm := zmod_sub_one_ne_self hx.1.1 j
    obtain ⟨ha_j_jp, hjp_j_a⟩ := symm_of_not_left hb hf (fun h ↦ ha ⟨j, h.symm⟩)
      (hx.1.2.1.ne hjp.symm) (fun h ↦ ha ⟨j + 1, h.symm⟩) (hx.2 a ha j) (hn_jla hjp)
    have hn_jm_a_j : ¬ r (x (j - 1)) a (x j) := by simpa [sub_add_cancel] using hx.2 a ha (j - 1)
    obtain ⟨ha_j_jm, -⟩ := symm_of_not_left hb hf (fun h ↦ ha ⟨j, h.symm⟩)
      (hx.1.2.1.ne hjm.symm) (fun h ↦ ha ⟨j - 1, h.symm⟩)
      (fun h ↦ (hf.flip_or_shift h).elim (hn_alk hjm) hn_jm_a_j) (hn_jla hjm)
    have hstep := zmodCycleOrder_step hx.1.1 j
    have ha_jp_jm := h3.inner_mid_trans ha_j_jm ((hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift hstep))
    have hjp_jm_a := h2'.inner_left_trans hjp_j_a
      ((hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift.cyclic_right hstep))
    exact hn_jm_a_j (h2.inner_right_trans
      (cyclic_of_not_symm hc hd hf ha_jp_jm (hc'.asymm hjp_jm_a)).2 ha_j_jp)
  have hjak : r (x j) a (x k) := by
    rcases mem_line_iff.mp (hline.mem_line (hx.1.2.1.ne hjk) a) with h | h | h | h | h
    exacts [(hn_alk hjk h).elim, h, (hn_jla hjk.symm h).elim, (ha ⟨j, h.symm⟩).elim,
      (ha ⟨k, h.symm⟩).elim]
  have hk_ne_jp1 : k ≠ j + 1 := fun heq ↦ hx.2 a ha j (heq ▸ hjak)
  have hmid {l : ZMod p} (hjl : zmodCycleOrder p j l k) :
      (r a (x j) (x l) ∧ r (x l) (x j) a) ∧ (r a (x k) (x l) ∧ r (x l) (x k) a) := by
    obtain ⟨hjl_ne, hlk_ne, -⟩ := hcyc.isStrictTriple hjl
    have hr_jlk : r (x j) (x l) (x k) := (hx.1.2.2 _ _ _).mpr hjl
    have hn_jal : ¬ r (x j) a (x l) := fun h ↦ hn_alk hlk_ne (h3'.inner_shift_trans hr_jlk h)
    have hn_lak : ¬ r (x l) a (x k) := fun h ↦ hn_jla hjl_ne.symm (h2.inner_right_trans hr_jlk h)
    exact ⟨symm_of_not_left hb hf (fun h ↦ ha ⟨j, h.symm⟩) (hx.1.2.1.ne hjl_ne)
        (fun h ↦ ha ⟨l, h.symm⟩) hn_jal (hn_jla hjl_ne.symm),
      symm_of_not_left hb hf (fun h ↦ ha ⟨k, h.symm⟩) (hx.1.2.1.ne hlk_ne.symm)
        (fun h ↦ ha ⟨l, h.symm⟩) (fun h ↦ (hf.flip_or_shift h).elim (hn_alk hlk_ne) hn_lak)
        (fun h ↦ (hf.flip_or_shift h).elim hn_lak (hn_alk hlk_ne))⟩
  have hk_eq_jp2 : k = j + 2 := by
    by_contra hk_ne_jp2
    have hd0 : (k - j).val ≠ 0 := by simpa using val_sub_ne (k := 0) (by simpa using hjk.symm)
    have hd1 : (k - j).val ≠ 1 := by simpa using val_sub_ne (k := 1) (by simpa using hk_ne_jp1)
    have hd2 : (k - j).val ≠ 2 := by simpa using val_sub_ne (k := 2) (by simpa using hk_ne_jp2)
    have hz_j_jp1_k : zmodCycleOrder p j (j + 1) k := by
      simpa using zmodCycleOrder_add_nat j k (k := 1) (by omega) (by omega)
    have hz_j_jp2_k : zmodCycleOrder p j (j + 2) k := by
      simpa using zmodCycleOrder_add_nat j k (k := 2) (by omega) (by omega)
    have hval1 : (k - (j + 1)).val = (k - j).val - 1 := by
      have heq : k - (j + 1) = ((((k - j).val - 1 : ℕ)) : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; push_cast; ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
    have hz_jp1_jp2_k : zmodCycleOrder p (j + 1) (j + 2) k := by
      rw [show j + 2 = (j + 1) + ((1 : ℕ) : ZMod p) by push_cast; ring]
      exact zmodCycleOrder_add_nat (j + 1) k (k := 1) (by omega) (by omega)
    have hr_j_jp1_jp2 : r (x j) (x (j + 1)) (x (j + 2)) := by
      simpa [add_assoc, one_add_one_eq_two] using hx.1.step_valid (j + 1)
    obtain ⟨⟨ha_j_jp2, hjp2_j_a⟩, -⟩ := hmid hz_j_jp2_k
    have ha_j_jp1 := h2.inner_right_trans ha_j_jp2 hr_j_jp1_jp2
    have ha_jp1_jp2 := h3.inner_mid_trans ha_j_jp2 hr_j_jp1_jp2
    have hjp1_jp2_a := h2'.inner_left_trans (hmid hz_j_jp1_k).2.2
      ((hx.1.2.2 _ _ _).mpr hz_jp1_jp2_k)
    have hjp2_ne_jp1 : j + 2 ≠ j + 1 := by
      simpa [add_assoc, one_add_one_eq_two] using zmod_add_one_ne_self hx.1.1 (j + 1)
    rcases mem_line_iff.mp (hline.mem_line (hx.1.2.1.ne hjp2_ne_jp1) a) with h | h | h | h | h
    exacts [hc.asymm ha_jp1_jp2 h, hc.asymm hjp2_j_a (h2.inner_right_trans h ha_j_jp1),
      hc'.asymm hjp1_jp2_a h, ha ⟨j + 2, h.symm⟩, ha ⟨j + 1, h.symm⟩]
  have hz_step : zmodCycleOrder p j (j + 1) k := by
    rw [hk_eq_jp2]; simpa [add_assoc, one_add_one_eq_two] using zmodCycleOrder_step hx.1.1 (j + 1)
  exact ⟨j, k, hj, hk, hjk, hjak, hk_ne_jp1, hk_eq_jp2, (hmid hz_step).1, (hmid hz_step).2⟩

/-- Minimal segment intersections with a maximal cycle circuit $x : \mathbb{Z}_p \to V$: for every
external point $a \notin \mathrm{range}(x)$, there exist $j, k \in \mathbb{Z}_p$ satisfying
$[x_j, a] \cap \mathrm{range}(x) = \{x_j\}$, $[a, x_k] \cap \mathrm{range}(x) = \{x_k\}$,
$j \neq k$, $r(x_j, a, x_k)$, $k \neq j + 1$, and $k = j + 2$. -/
theorem exists_closedSegment_inter_range_eq (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x) :
    ∃ j k : ZMod p,
      closedSegment r (x j) a ∩ Set.range x = {x j} ∧
      closedSegment r a (x k) ∩ Set.range x = {x k} ∧
      j ≠ k ∧ r (x j) a (x k) ∧ k ≠ j + 1 ∧ k = j + 2 := by
  obtain ⟨j, k, hj, hk, hjk, hjak, hk1, hk2, -⟩ := closedSegment_min_aux hb hc hd hf h2 hx ha
  exact ⟨j, k, hj, hk, hjk, hjak, hk1, hk2⟩

private lemma twin_all_other_aux (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x) :
    ∃ i : ZMod p, r (x (i - 1)) a (x (i + 1)) ∧ ∀ l ≠ i, r (x i) (x l) a ∧ r a (x l) (x i) := by
  obtain ⟨hc', -, -, h3', -⟩ := bcdf2_tools hb hc hd hf h2
  obtain ⟨j, k, -, -, -, hjak, -, rfl, ⟨ha_j_i, hi_j_a⟩, ⟨ha_k_i, hi_k_a⟩⟩ :=
    closedSegment_min_aux hb hc hd hf h2 hx ha
  let i := j + 1
  have hij : i - 1 = j := by simp [i]
  have hik : i + 1 = j + 2 := by simp [i]; ring
  refine ⟨i, by rwa [hij, hik], fun l hli ↦ ?_⟩
  rcases eq_or_ne l (i - 1) with rfl | hlm; · rw [hij]; exact ⟨hi_j_a, ha_j_i⟩
  rcases eq_or_ne l (i + 1) with rfl | hlp; · rw [hik]; exact ⟨hi_k_a, ha_k_i⟩
  obtain ⟨-, hr_l_i_ip1, -⟩ := hx.1.adj_other_valid i l hli hlp
  obtain ⟨-, hr_l_im1_i, -⟩ :=
    hx.1.adj_other_valid (i - 1) l hlm (by simpa [sub_add_cancel] using hli)
  rw [sub_add_cancel] at hr_l_im1_i
  exact symm_of_not_left hb hf (hx.1.2.1.ne hli.symm) (fun h ↦ ha ⟨l, h⟩) (fun h ↦ ha ⟨i, h⟩)
    (fun h ↦ hc'.asymm (hij.symm ▸ hi_j_a) (h3'.inner_shift_trans h hr_l_im1_i))
    (fun h ↦ hc.asymm (hik.symm ▸ ha_k_i) (h3'.inner_shift_trans hr_l_i_ip1 h))

/-- Existence and uniqueness of the twin fiber index $i \in \mathbb{Z}_p$ satisfying
$r(x_{i - 1}, a, x_{i + 1})$ for any external point $a \notin \mathrm{range}(x)$. -/
theorem existsUnique_twin_index (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x) :
    ∃! i : ZMod p, r (x (i - 1)) a (x (i + 1)) := by
  have : NeZero p := ⟨by have := hx.1.1; omega⟩
  obtain ⟨hc', h3, -, -, -⟩ := bcdf2_tools hb hc hd hf h2
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  obtain ⟨i, hia, hall⟩ := twin_all_other_aux hb hc hd hf h2 hx ha
  refine ⟨i, hia, fun l hl ↦ ?_⟩
  by_contra hli
  rcases eq_or_ne (l - 1) i with hlm | hlm
  · exact hc.asymm (hall (l + 1) fun hlp ↦ zmod_sub_one_ne_add_one hx.1.1 l (hlm.trans hlp.symm)).1
      (hlm ▸ hl)
  rcases eq_or_ne (l + 1) i with hlp | hlp
  · exact hc'.asymm (hall (l - 1) hlm).2 (hlp ▸ hl)
  have hv0 : (i - (l - 1)).val ≠ 0 := by simpa using val_sub_ne (k := 0) (by simpa using hlm.symm)
  have hv1 : (i - (l - 1)).val ≠ 1 := by
    simpa [sub_add_cancel] using val_sub_ne (k := 1) (a := l - 1) (by simpa using Ne.symm hli)
  have hv2 : (i - (l - 1)).val ≠ 2 :=
    val_sub_ne (k := 2) (a := l - 1) fun h ↦ hlp (by rw [h]; push_cast; ring)
  have hz : zmodCycleOrder p (l - 1) (l + 1) i := by
    rw [show l + 1 = (l - 1) + ((2 : ℕ) : ZMod p) by push_cast; ring]
    exact zmodCycleOrder_add_nat (l - 1) i (k := 2) (by omega) (by omega)
  exact hc.asymm (hall (l + 1) hlp).1
    (h3.inner_mid_trans ((hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift.cyclic_right hz)) hl)

/-- Every cycle vertex $x_l$ ($l \neq i$) lies symmetrically between $x_i$ and its external twin
$a \notin \mathrm{range}(x)$. -/
theorem twin_between_cycle_of_ne (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x)
    {i l : ZMod p} (hi : r (x (i - 1)) a (x (i + 1))) (hli : l ≠ i) :
    r (x i) (x l) a ∧ r a (x l) (x i) := by
  obtain ⟨i₀, hi₀, hall⟩ := twin_all_other_aux hb hc hd hf h2 hx ha
  obtain ⟨_, _, huniq⟩ := existsUnique_twin_index hb hc hd hf h2 hx ha
  exact (huniq i hi).trans (huniq i₀ hi₀).symm ▸ hall l
    ((huniq i hi).trans (huniq i₀ hi₀).symm ▸ hli)

private lemma cyclic_twin_subst (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) (h3' : IsInnerShiftTrans r)
    {x₀ y₀ u v : V} (hcyc : r x₀ u v ∧ r u v x₀ ∧ r v x₀ u) (hu : r y₀ u x₀) (hv : r x₀ v y₀) :
    r y₀ u v ∧ r u v y₀ ∧ r v y₀ u := by
  have hyuv := h2.inner_right_trans hu hcyc.2.1
  have huvy := h3'.inner_shift_trans hv hcyc.1
  exact ⟨hyuv, huvy, (symm_or_cyclic_of_cdf hc hd hf hyuv).elim
    (fun hp ↦ (hp.2.2.2.1 huvy).elim) (fun hcy ↦ hcy.2.1)⟩

/-- Replacing $x_i$ by an external twin $a \notin \mathrm{range}(x)$ preserves
`IsEmbeddedCycleOrder`. -/
theorem isEmbeddedCycleOrder_update (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x)
    {i : ZMod p} (hi : r (x (i - 1)) a (x (i + 1))) :
    IsEmbeddedCycleOrder r (Function.update x i a) := by
  classical
  have : NeZero p := ⟨by have := hx.1.1; omega⟩
  have h3' := isInnerShiftTrans_of_bcdf2 hb hc hd hf h2
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  let x' := Function.update x i a
  have hx'_inj : Function.Injective x' := fun u v huv ↦ by
    by_cases hui : u = i <;> by_cases hvi : v = i
    · exact hui.trans hvi.symm
    · subst hui; simp only [x', Function.update_self, Function.update_of_ne hvi] at huv
      exact (ha ⟨v, huv.symm⟩).elim
    · subst hvi; simp only [x', Function.update_self, Function.update_of_ne hui] at huv
      exact (ha ⟨u, huv⟩).elim
    · simp only [x', Function.update_of_ne hui, Function.update_of_ne hvi] at huv
      exact hx.1.2.1 huv
  have horb {v w : ZMod p} (hz : zmodCycleOrder p i v w) :
      r (x' i) (x' v) (x' w) ∧ r (x' v) (x' w) (x' i) ∧ r (x' w) (x' i) (x' v) := by
    obtain ⟨hiv, -, hiw⟩ := hcyc.isStrictTriple hz
    simp only [x', Function.update_self, Function.update_of_ne hiv.symm,
      Function.update_of_ne hiw.symm]
    exact cyclic_twin_subst hc hd hf h2 h3'
      ⟨(hx.1.2.2 _ _ _).mpr hz, (hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift hz),
        (hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift.cyclic_right hz)⟩
      (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hiv.symm).2
      (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hiw.symm).1
  refine isEmbeddedCycleOrder_of_imp hx.1.1 hc hd hx'_inj fun u v w hz ↦ ?_
  by_cases hui : u = i; · subst hui; exact (horb hz).1
  by_cases hvi : v = i; · subst hvi; exact (horb (hcyc.isCyclicShift hz)).2.2
  by_cases hwi : w = i; · subst hwi; exact (horb (hcyc.isCyclicShift.cyclic_right hz)).2.1
  simp only [Function.update_of_ne hui, Function.update_of_ne hvi, Function.update_of_ne hwi]
  exact (hx.1.2.2 _ _ _).mpr hz

private lemma not_rel_same_twin_right (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a b : V}
    (ha : a ∉ Set.range x) (hb_out : b ∉ Set.range x) {i : ZMod p}
    (hia : r (x (i - 1)) a (x (i + 1))) (hib : r (x (i - 1)) b (x (i + 1))) :
    ¬ r a b (x (i + 1)) := fun H ↦ by
  obtain ⟨hc', -, h2', h3', -⟩ := bcdf2_tools hb hc hd hf h2
  have hip := zmod_add_one_ne_self hx.1.1 i; have him := zmod_sub_one_ne_self hx.1.1 i
  obtain ⟨ha_ip_1, ha_ip_2⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx ha hia hip
  obtain ⟨-, hb_ip_2⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx hb_out hib hip
  obtain ⟨hb_im_1, hb_im_2⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx hb_out hib him
  have hab_xi := h2'.inner_left_trans ha_ip_2 H
  rcases symm_or_cyclic_of_cdf hc hd hf hab_xi with ⟨hxi_ba, -⟩ | ⟨hbi_a, -⟩
  · rcases symm_or_cyclic_of_cdf hc hd hf (h2.inner_right_trans hab_xi hb_im_2) with
      ⟨hxm_ba, -⟩ | ⟨hbm_a, -⟩
    · exact hc'.asymm H (h3'.inner_shift_trans hia hxm_ba)
    · exact hc.asymm hb_im_1 (h2.inner_right_trans hxi_ba hbm_a)
  · exact hc.asymm hb_ip_2 (h2.inner_right_trans hbi_a ha_ip_1)

/-- At most one external vertex $a \notin \mathrm{range}(x)$ can share a given twin fiber index
$i \in \mathbb{Z}_p$ of a maximal cycle circuit $x$. -/
theorem twin_unique (hb : IsTripleTotal r) (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) {p : ℕ} {x : ZMod p → V}
    (hx : IsMaximalCycleCircuit r x) {a b : V} (ha : a ∉ Set.range x) (hb_out : b ∉ Set.range x)
    {i : ZMod p} (hia : r (x (i - 1)) a (x (i + 1))) (hib : r (x (i - 1)) b (x (i + 1))) :
    a = b := by
  by_contra hab
  obtain ⟨-, -, -, h3', hline⟩ := bcdf2_tools hb hc hd hf h2
  have him := zmod_sub_one_ne_self hx.1.1 i
  have ha_im := twin_between_cycle_of_ne hb hc hd hf h2 hx ha hia him
  have hb_im := twin_between_cycle_of_ne hb hc hd hf h2 hx hb_out hib him
  have hr_amb := (symm_of_not_left hb hf (fun h ↦ ha ⟨i - 1, h.symm⟩) (fun h ↦ hb_out ⟨i - 1, h⟩)
    hab (fun h ↦ not_rel_same_twin_right hb hc hd hf h2 hx ha hb_out hia hib
      (h3'.inner_shift_trans hib h))
    (fun h ↦ not_rel_same_twin_right hb hc hd hf h2 hx hb_out ha hib hia
      (h3'.inner_shift_trans hia h))).1
  rcases mem_line_iff.mp (hline.mem_line hab (x i)) with h | h | h | h | h
  exacts [hc.asymm ha_im.1 (h2.inner_right_trans h hr_amb),
    hc.asymm ha_im.2 (h2.inner_right_trans h hb_im.1),
    hc.asymm hr_amb (h2.inner_right_trans h hb_im.2), ha ⟨i, h⟩, hb_out ⟨i, h⟩]

/-- For any external twin $a \notin \mathrm{range}(x)$ at fiber $i$ ($r(x_{i - 1}, a, x_{i + 1})$),
$[x_i, a] \cap [a, x_i] = V$. -/
theorem closedSegment_inter_eq_univ (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x)
    {i : ZMod p} (hi : r (x (i - 1)) a (x (i + 1))) :
    closedSegment r (x i) a ∩ closedSegment r a (x i) = Set.univ := by
  classical
  have : NeZero p := ⟨by have := hx.1.1; omega⟩
  obtain ⟨hc', h3, h2', -, -⟩ := bcdf2_tools hb hc hd hf h2
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  ext z; simp only [Set.mem_inter_iff, mem_closedSegment_iff, Set.mem_univ, iff_true]
  rcases eq_or_ne z (x i) with rfl | hzxi; · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  rcases eq_or_ne z a with rfl | hza; · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  by_cases hz : z ∈ Set.range x
  · obtain ⟨l, rfl⟩ := hz
    obtain ⟨h1, h2_l⟩ :=
      twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi (fun h ↦ hzxi (congrArg x h))
    exact ⟨Or.inl h1, Or.inl h2_l⟩
  · obtain ⟨j, hj, -⟩ := existsUnique_twin_index hb hc hd hf h2 hx hz
    have hji : j ≠ i := fun heq ↦ hza (twin_unique hb hc hd hf h2 hx hz ha (heq ▸ hj) hi)
    let m : ZMod p := if i + 1 = j then i - 1 else i + 1
    have hmi : m ≠ i := by
      dsimp only [m]; split_ifs
      exacts [zmod_sub_one_ne_self hx.1.1 i, zmod_add_one_ne_self hx.1.1 i]
    have hmj : m ≠ j := by
      dsimp only [m]; split_ifs with h; exacts [h ▸ zmod_sub_one_ne_add_one hx.1.1 i, h]
    have hCz := isEmbeddedCycleOrder_update hb hc hd hf h2 hx hz hj
    obtain ⟨h_i_m_a, h_a_m_i⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hmi
    obtain ⟨h_i_j_a, h_a_j_i⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hji
    obtain ⟨h_j_i_z, h_z_i_j⟩ := twin_between_cycle_of_ne hb hc hd hf h2 hx hz hj hji.symm
    rcases hcyc.dichotomy hji.symm hmj.symm hmi.symm with ⟨hz1, -⟩ | ⟨hz2, -⟩
    · have h_iza := h2'.inner_left_trans h_i_m_a (by
        simpa [Function.update_of_ne hji.symm, Function.update_of_ne hmj] using
          (hCz.2.2 i j m).mpr hz1)
      exact ⟨Or.inl h_iza, Or.inl <| (symm_or_cyclic_of_cdf hc hd hf h_iza).elim (fun hp ↦ hp.1)
        fun hcy ↦ (hc.asymm h_z_i_j (h3.inner_mid_trans hcy.1 h_a_j_i)).elim⟩
    · have h_azi := h3.inner_mid_trans h_a_m_i (by
        simpa [Function.update_of_ne hmj, Function.update_of_ne hji.symm] using
          (hCz.2.2 m j i).mpr (hcyc.isCyclicShift hz2))
      exact ⟨Or.inl <| (symm_or_cyclic_of_cdf hc hd hf h_azi).elim (fun hp ↦ hp.1)
        fun hcy ↦ (hc'.asymm h_j_i_z (h2'.inner_left_trans hcy.2.1 h_i_j_a)).elim, Or.inl h_azi⟩

/-- Circuit replacement: replacing $x_i$ in a maximal cycle circuit $x$ by an external twin
$a \notin \mathrm{range}(x)$ satisfying $r(x_{i - 1}, a, x_{i + 1})$ yields another maximal cycle
circuit. -/
theorem isMaximalCycleCircuit_update (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {a : V} (ha : a ∉ Set.range x)
    {i : ZMod p} (hi : r (x (i - 1)) a (x (i + 1))) :
    IsMaximalCycleCircuit r (Function.update x i a) := by
  classical
  obtain ⟨hc', -, -, h3', -⟩ := bcdf2_tools hb hc hd hf h2
  refine ⟨isEmbeddedCycleOrder_update hb hc hd hf h2 hx ha hi, fun b hb_out' m hm ↦ ?_⟩
  have hip := zmod_add_one_ne_self hx.1.1 i; have him := zmod_sub_one_ne_self hx.1.1 i
  by_cases hb_xi : b = x i
  · subst hb_xi
    by_cases hmi : m = i
    · subst hmi; simp only [Function.update_self, Function.update_of_ne hip] at hm
      exact hc.asymm (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hip).2 hm
    · by_cases hmp : m + 1 = i
      · subst i; simp only [Function.update_self,
          Function.update_of_ne (zmod_add_one_ne_self hx.1.1 m).symm] at hm
        exact hc'.asymm (by simpa using (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi him).1) hm
      · simp only [Function.update_of_ne hmi, Function.update_of_ne hmp] at hm
        exact hc.asymm (hx.1.adj_other_valid m i (Ne.symm hmi) (Ne.symm hmp)).1 hm
  · have hb_out : b ∉ Set.range x := fun ⟨k, hxk⟩ ↦ (eq_or_ne k i).elim
      (fun hki ↦ hb_xi (hki ▸ hxk.symm))
      (fun hki ↦ hb_out' ⟨k, by simpa [Function.update_of_ne hki] using hxk⟩)
    have hba : b ≠ a := fun h ↦ hb_out' ⟨i, by simp [h]⟩
    obtain ⟨j, hj, -⟩ := existsUnique_twin_index hb hc hd hf h2 hx hb_out
    have hji : j ≠ i := fun h ↦ hba (twin_unique hb hc hd hf h2 hx hb_out ha (h ▸ hj) hi)
    have hCb := isEmbeddedCycleOrder_update hb hc hd hf h2 hx hb_out hj
    by_cases hmi : m = i
    · subst hmi; simp only [Function.update_self, Function.update_of_ne hip] at hm
      have hb_m : r b (x m) (x (m + 1)) := (eq_or_ne j (m + 1)).elim
        (fun h ↦ h ▸ (twin_between_cycle_of_ne hb hc hd hf h2 hx hb_out hj hji.symm).2)
        (fun hjmp ↦ by simpa [Function.update_of_ne hji.symm, Function.update_of_ne hjmp.symm]
          using (hCb.adj_other_valid m j hji hjmp).2.1)
      exact hc.asymm hb_m
        (h3'.inner_shift_trans (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi hip).2 hm)
    · by_cases hmp : m + 1 = i
      · subst hmp; simp only [Function.update_self,
          Function.update_of_ne (zmod_add_one_ne_self hx.1.1 m).symm] at hm
        have him' : r (x (m + 1)) (x m) a := by
          simpa using (twin_between_cycle_of_ne hb hc hd hf h2 hx ha hi him).1
        have him_b : r (x m) (x (m + 1)) b := (eq_or_ne j m).elim
          (fun h ↦ h ▸ (twin_between_cycle_of_ne hb hc hd hf h2 hx hb_out hj hji.symm).1)
          (fun hjim ↦ by simpa [Function.update_of_ne hjim.symm, Function.update_of_ne hji.symm]
            using (hCb.adj_other_valid m j hjim hji).1)
        exact hc'.asymm him_b (h2.inner_right_trans him' hm)
      · simp only [Function.update_of_ne hmi, Function.update_of_ne hmp] at hm
        exact hx.2 b hb_out m hm

private noncomputable def mcToFun (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) (z : V) :
    standardSubdigraphSet p {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))} :=
  @dite _ (z ∈ Set.range x) (Classical.propDecidable _)
    (fun hz ↦ ⟨vVertex p (Classical.choose hz), vVertex_mem_standardSubdigraphSet p _ _⟩)
    (fun hz ↦
      let hi := existsUnique_twin_index hb hc hd hf h2 hx hz
      ⟨uVertex p (Classical.choose hi.exists),
        uVertex_mem_standardSubdigraphSet_iff.mpr ⟨z, hz, Classical.choose_spec hi.exists⟩⟩)

private noncomputable def mcInvFun {p : ℕ} {r : V → V → V → Prop} {x : ZMod p → V} :
    standardSubdigraphSet p {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))} → V
  | ⟨(i, false), _⟩ => x i
  | ⟨(_, true), hw⟩ =>
    Classical.choose ((mem_standardSubdigraphSet_iff.mp hw).resolve_left Bool.noConfusion)

private noncomputable def maximalCycleCircuitEquiv (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) :
    V ≃ standardSubdigraphSet p {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))} where
  toFun := mcToFun hb hc hd hf h2 hx
  invFun := mcInvFun
  left_inv z := by
    dsimp only [mcToFun]; split_ifs with hz
    · exact Classical.choose_spec hz
    · let hi := existsUnique_twin_index hb hc hd hf h2 hx hz
      have hi_mem : Classical.choose hi.exists ∈
          {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))} :=
        ⟨z, hz, Classical.choose_spec hi.exists⟩
      obtain ⟨ha_out, ha_rel⟩ := Classical.choose_spec hi_mem
      exact twin_unique hb hc hd hf h2 hx ha_out hz ha_rel (Classical.choose_spec hi.exists)
  right_inv := fun ⟨⟨i, b⟩, hw⟩ ↦ by
    cases b
    · dsimp only [mcInvFun, mcToFun]; split_ifs with h
      · exact Subtype.ext (Prod.ext (hx.1.2.1 (Classical.choose_spec h)) rfl)
      · exact (h ⟨i, rfl⟩).elim
    · have hi := (mem_standardSubdigraphSet_iff.mp hw).resolve_left Bool.noConfusion
      obtain ⟨ha_out, ha_rel⟩ := Classical.choose_spec hi
      dsimp only [mcInvFun, mcToFun]; split_ifs with h
      · exact (ha_out h).elim
      · let hu := existsUnique_twin_index hb hc hd hf h2 hx ha_out
        exact Subtype.ext (Prod.ext (hu.unique (Classical.choose_spec hu.exists) ha_rel) rfl)

private lemma maximalCycleCircuitEquiv_map_rel_iff (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) {u v w : V} :
    let e := maximalCycleCircuitEquiv hb hc hd hf h2 hx
    (((duplicatedCycleDigraph p).induce (standardSubdigraphSet p
      {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))})).quasimetricBetweenness)
      (e u) (e v) (e w) ↔ r u v w := by
  let I : Set (ZMod p) := {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))}
  let W := standardSubdigraphSet p I; let e := maximalCycleCircuitEquiv hb hc hd hf h2 hx
  have : NeZero p := ⟨by have := hx.1.1; omega⟩
  obtain ⟨hc', -, -, h3', -⟩ := bcdf2_tools hb hc hd hf h2
  have hcyc := isStrictCycleOrder_zmodCycleOrder p
  have hW : CoversAllFibers W := coversAllFibers_standardSubdigraphSet p I
  have hs_line := hasUniqueLine_quasimetricBetweenness_induce (by have := hx.1.1; omega)
    (isStronglyConnected_induce_of_coversAllFibers (by have := hx.1.1; omega) hW)
  have he_cycle (i : ZMod p) : e (x i) = ⟨vVertex p i, vVertex_mem_standardSubdigraphSet p I i⟩ :=
    e.apply_symm_apply ⟨vVertex p i, vVertex_mem_standardSubdigraphSet p I i⟩
  have he_spec (z : V) : z = x (e z).1.1 ∨ (z ∉ Set.range x ∧
      r (x ((e z).1.1 - 1)) z (x ((e z).1.1 + 1)) ∧ (e z).1 = uVertex p (e z).1.1) := by
    have hinv : e.symm (e z) = z := e.left_inv z
    rcases ez_sub : e z with ⟨⟨i, false | true⟩, hw'⟩
    · rw [ez_sub] at hinv; exact Or.inl hinv.symm
    · rw [ez_sub] at hinv
      have hi_mem : i ∈ I := (mem_standardSubdigraphSet_iff.mp hw').resolve_left Bool.noConfusion
      obtain ⟨ha_out, ha_rel⟩ := Classical.choose_spec hi_mem
      have hz_eq : z = Classical.choose hi_mem := hinv.symm
      exact Or.inr ⟨hz_eq ▸ ha_out, hz_eq ▸ ha_rel, by simp [uVertex_def]⟩
  have hsubst {z : V} {i : ZMod p} (hzi : (e z).1.1 = i) {q s : V}
      (hq_f : (e q).1.1 ≠ i) (hs_f : (e s).1.1 ≠ i)
      (horb : r (x i) q s ∧ r q s (x i) ∧ r s (x i) q) :
      r z q s ∧ r q s z ∧ r s z q := by
    subst hzi
    rcases he_spec z with h_eq | ⟨hz_out, hz_rel, -⟩; · rwa [h_eq]
    have huniv := closedSegment_inter_eq_univ hb hc hd hf h2 hx hz_out hz_rel
    have hq_seg : q ∈ closedSegment r (x (e z).1.1) z ∩ closedSegment r z (x (e z).1.1) := by
      rw [huniv]; trivial
    have hs_seg : s ∈ closedSegment r (x (e z).1.1) z ∩ closedSegment r z (x (e z).1.1) := by
      rw [huniv]; trivial
    exact cyclic_twin_subst hc hd hf h2 h3' horb
      ((mem_closedSegment_iff.mp hq_seg.2).resolve_right (not_or.mpr
        ⟨fun h ↦ hq_f (congrArg (fun t ↦ (e t).1.1) h),
          fun h ↦ hq_f (by rw [h, he_cycle, vVertex_fst])⟩))
      ((mem_closedSegment_iff.mp hs_seg.1).resolve_right (not_or.mpr
        ⟨fun h ↦ hs_f (by rw [h, he_cycle, vVertex_fst]),
          fun h ↦ hs_f (congrArg (fun t ↦ (e t).1.1) h)⟩))
  have hfwd {a b c : V}
      (hs : ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness (e a) (e b) (e c)) :
      r a b c := by
    rw [quasimetricBetweenness_induce_iff_of_coversAllFibers (by have := hx.1.1; omega) hW,
      quasimetricBetweenness_duplicatedCycleDigraph_iff (by have := hx.1.1; omega)] at hs
    rcases hs with hzc | ⟨hne_val, hfst_eq, hb_ne⟩
    · obtain ⟨hij, hjk, hik⟩ := hcyc.isStrictTriple hzc
      have horb1 := hsubst rfl (by rw [he_cycle, vVertex_fst]; exact hij.symm)
        (by rw [he_cycle, vVertex_fst]; exact hik.symm)
        ⟨(hx.1.2.2 _ _ _).mpr hzc, (hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift hzc),
          (hx.1.2.2 _ _ _).mpr (hcyc.isCyclicShift.cyclic_right hzc)⟩
      have horb2 := hsubst rfl (by rw [he_cycle, vVertex_fst]; exact hjk.symm) hij
        ⟨horb1.2.1, horb1.2.2, horb1.1⟩
      exact (hsubst rfl hik hjk ⟨horb2.2.1, horb2.2.2, horb2.1⟩).2.1
    · have hac : a ≠ c := fun h ↦ hne_val (congrArg (fun t ↦ (e t).1) h)
      have hba : b ≠ a := fun h ↦ hb_ne (congrArg (fun t ↦ (e t).1.1) h)
      have hbc : b ≠ c := fun h ↦ hb_ne ((congrArg (fun t ↦ (e t).1.1) h).trans hfst_eq.symm)
      rcases he_spec a with ha_x | ⟨ha_out, ha_rel, ha_u⟩
      · rcases he_spec c with hc_x | ⟨hc_out, hc_rel, -⟩
        · exact (hac (ha_x.trans (hfst_eq ▸ hc_x.symm))).elim
        · rw [← hfst_eq] at hc_rel
          have hv_mem : b ∈ closedSegment r (x (e a).1.1) c ∩ closedSegment r c (x (e a).1.1) := by
            rw [closedSegment_inter_eq_univ hb hc hd hf h2 hx hc_out hc_rel]; trivial
          exact (mem_closedSegment_iff.mp (ha_x ▸ hv_mem.1)).resolve_right (not_or.mpr ⟨hba, hbc⟩)
      · rcases he_spec c with hc_x | ⟨_, _, hc_u⟩
        · have hv_mem : b ∈ closedSegment r (x (e a).1.1) a ∩ closedSegment r a (x (e a).1.1) := by
            rw [closedSegment_inter_eq_univ hb hc hd hf h2 hx ha_out ha_rel]; trivial
          rw [hfst_eq, ← hc_x] at hv_mem
          exact (mem_closedSegment_iff.mp hv_mem.2).resolve_right (not_or.mpr ⟨hba, hbc⟩)
        · exact (hne_val (ha_u.trans (hfst_eq ▸ hc_u.symm))).elim
  refine ⟨hfwd, fun h ↦ ?_⟩
  obtain ⟨huv, hvw, huw⟩ := hd.pairwise_ne h
  rcases mem_line_iff.mp (hs_line.mem_line (e.injective.ne huw) (e v)) with
    hs1 | hs2 | hs3 | hs4 | hs5
  exacts [(hc'.asymm h (hfwd hs1)).elim, hs2, (hc.asymm h (hfwd hs3)).elim,
    (huv (e.injective hs4).symm).elim, (hvw (e.injective hs5)).elim]

/-- Explicit ternary relation isomorphism from $(V, r)$ equipped with a maximal cycle circuit
$x : \mathbb{Z}_p \to V$ onto the quasimetric betweenness of the induced subdigraph of
`duplicatedCycleDigraph p` on `standardSubdigraphSet p I`. -/
noncomputable def relIso_induce_standardSubdigraphSet (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r)
    {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x) :
    RelIso r (((duplicatedCycleDigraph p).induce (standardSubdigraphSet p
      {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))})).quasimetricBetweenness) where
  toEquiv := maximalCycleCircuitEquiv hb hc hd hf h2 hx
  map_rel_iff' := maximalCycleCircuitEquiv_map_rel_iff hb hc hd hf h2 hx

/-- Evaluation of `relIso_induce_standardSubdigraphSet` on primary cycle vertices $x_i \mapsto v_i$.
-/
theorem relIso_induce_standardSubdigraphSet_apply_cycle (hb : IsTripleTotal r)
    (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r)
    (h2 : IsInnerRightTrans r) {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x)
    (i : ZMod p) :
    (relIso_induce_standardSubdigraphSet hb hc hd hf h2 hx (x i) : ZMod p × Bool) = vVertex p i :=
  congrArg Subtype.val ((maximalCycleCircuitEquiv hb hc hd hf h2 hx).apply_symm_apply
    ⟨vVertex p i, vVertex_mem_standardSubdigraphSet p _ i⟩)

/-- Evaluation of `relIso_induce_standardSubdigraphSet` on duplicated vertices $y_i \mapsto u_i$. -/
theorem relIso_induce_standardSubdigraphSet_apply_twin (hb : IsTripleTotal r)
    (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r)
    (h2 : IsInnerRightTrans r) {p : ℕ} {x : ZMod p → V} (hx : IsMaximalCycleCircuit r x)
    {a : V} (ha : a ∉ Set.range x) {i : ZMod p} (hi : r (x (i - 1)) a (x (i + 1))) :
    (relIso_induce_standardSubdigraphSet hb hc hd hf h2 hx a : ZMod p × Bool) = uVertex p i := by
  change (mcToFun hb hc hd hf h2 hx a : ZMod p × Bool) = uVertex p i
  dsimp only [mcToFun]; rw [dite_eq_right (fun h ↦ (ha h).elim)]
  let hu := existsUnique_twin_index hb hc hd hf h2 hx ha
  exact congrArg (uVertex p) (hu.unique (Classical.choose_spec hu.exists) hi)

end MaximalCircuitStructure

end

@[expose] public section

section MainCharacterizationAndWitnesses

/-- Bidirectional characterization of finite locally ordered ternary relations violating endpoint
symmetry **A**: `{B, C, D, F, 2}` together with `¬ A` holds if and only if $r$ is isomorphic to
`((duplicatedCycleDigraph p).induce W).quasimetricBetweenness` for some $3 \le p \le |V| \le 2p$
and fiber-covering strongly connected induced subdigraph $W \subseteq \mathbb{Z}_p \times
\mathrm{Bool}$. -/
theorem bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle {V : Type*} [Finite V]
    {r : V → V → V → Prop} :
    (IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsFlipOrShift r ∧
      IsInnerRightTrans r ∧ ¬ IsSymmetricEnds r) ↔
    ∃ (p : ℕ) (W : Set (ZMod p × Bool)),
      3 ≤ p ∧ p ≤ Nat.card V ∧ Nat.card V ≤ 2 * p ∧ CoversAllFibers W ∧
      ((duplicatedCycleDigraph p).induce W).IsStronglyConnected ∧
      Nonempty (RelIso r ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness) := by
  refine ⟨fun ⟨hb, hc, hd, hf, h2, ha⟩ ↦ ?_, fun ⟨p, W, hp3, _, _, hW, hsc, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨p, x, hp3, hpcard, hx⟩ := exists_isMaximalCycleCircuit hb hc hd hf h2 ha
    let I : Set (ZMod p) := {i : ZMod p | ∃ a ∉ Set.range x, r (x (i - 1)) a (x (i + 1))}
    let e := relIso_induce_standardSubdigraphSet hb hc hd hf h2 hx
    exact ⟨p, standardSubdigraphSet p I, hp3, hpcard,
      (Nat.card_congr e.toEquiv).trans_le (natCard_standardSubdigraphSet_bounds (by omega) I).2,
      coversAllFibers_standardSubdigraphSet p I,
      isStronglyConnected_induce_of_coversAllFibers (by omega)
        (coversAllFibers_standardSubdigraphSet p I), ⟨e⟩⟩
  · obtain ⟨_, hb, hc, _, hd, h2, hf⟩ :=
      quasimetricBetweenness_induce_postulates (by omega : 2 ≤ p) hsc
    exact ⟨e.isTripleTotal_iff.mpr hb, e.isRightAsymm_iff.mpr hc, e.isStrictTriple_iff.mpr hd,
      (relIso_isFlipOrShift_iff e).mpr (isFlipOrShift_iff.mpr hf), e.isInnerRightTrans_iff.mpr h2,
      mt e.isSymmetricEnds_iff.mp (not_isSymmetricEnds_quasimetricBetweenness_induce hp3 hW)⟩

/-- Digraph and simple-graph characterization of finite locally ordered ternary relations: for any
finite type $V$ and ternary relation $r : V \to V \to V \to \mathrm{Prop}$ satisfying **B**, **C**,
**D**, **F**, and **2**, either $r$ violates **A** and is isomorphic to the quasimetric betweenness
of a strongly connected induced subdigraph of `duplicatedCycleDigraph p` for some $3 \le p \le |V|
\le 2p$, or $r$ satisfies **A** and equals `G.metricBetweenness` for a preconnected simple graph $G$
on $V$ isomorphic to $P_{|V|}$ or $C_4$. -/
theorem locallyOrdered_characterization {V : Type*} [Finite V] {r : V → V → V → Prop}
    (hb : IsTripleTotal r) (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r)
    (h2 : IsInnerRightTrans r) :
    (¬ IsSymmetricEnds r ∧ ∃ (p : ℕ) (W : Set (ZMod p × Bool)),
      3 ≤ p ∧ p ≤ Nat.card V ∧ Nat.card V ≤ 2 * p ∧
      ((duplicatedCycleDigraph p).induce W).IsStronglyConnected ∧
      Nonempty (RelIso r ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness)) ∨
    (IsSymmetricEnds r ∧ ∃ G : SimpleGraph V, G.Preconnected ∧
      (Nonempty (G ≃g SimpleGraph.pathGraph (Nat.card V)) ∨
        (Nat.card V = 4 ∧ Nonempty (G ≃g SimpleGraph.cycleGraph 4))) ∧
      r = G.metricBetweenness) := by
  by_cases ha : IsSymmetricEnds r
  · exact Or.inr ⟨ha, IsPreBetweenness.exists_simpleGraph_metricBetweenness_eq ⟨ha, hb, hc, hd, h2⟩⟩
  · obtain ⟨p, W, hp3, hpcard, hcard, _, hsc, he⟩ :=
      bcdf2_and_not_isSymmetricEnds_iff_relIso_induced_duplicatedCycle.mp ⟨hb, hc, hd, hf, h2, ha⟩
    exact Or.inl ⟨ha, p, W, hp3, hpcard, hcard, hsc, he⟩

/-- Strict cyclic order on `ℤ` induced by the standard linear order:
$(a < b \wedge b < c) \vee (b < c \wedge c < a) \vee (c < a \wedge a < b)$. -/
def intCycleOrder (a b c : ℤ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)
lemma intCycleOrder_def :
    intCycleOrder = fun a b c : ℤ ↦ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := rfl
@[simp, grind =] lemma intCycleOrder_iff {a b c : ℤ} :
    intCycleOrder a b c ↔ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := Iff.rfl

/-- `intCycleOrder` is a strict cycle order on `ℤ`. -/
theorem isStrictCycleOrder_intCycleOrder : IsStrictCycleOrder intCycleOrder := by
  rw [isStrictCycleOrder_iff, isTripleTotal_iff, isRightAsymm_iff, isStrictTriple_iff,
    isCyclicShift_iff, isInnerRightTrans_iff]
  refine ⟨fun a b c hab hbc hac ↦ ?_, fun a b c h1 h2 ↦ ?_, fun a b c h ↦ ?_, fun a b c h ↦ ?_,
    fun a b c x h1 h2 ↦ ?_⟩
  · simp only [intCycleOrder_iff]
    rcases lt_trichotomy a b with h1 | e1 | h1 <;>
      rcases lt_trichotomy b c with h2 | e2 | h2 <;> rcases lt_trichotomy a c with h3 | e3 | h3
    all_goals tauto
  · simp only [intCycleOrder_iff] at h1 h2
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [intCycleOrder_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [intCycleOrder_iff] at h ⊢; tauto
  · simp only [intCycleOrder_iff] at h1 h2 ⊢
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    all_goals
      first
      | exact Or.inl ⟨by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      | exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- `intCycleOrder` violates endpoint symmetry **A** (`¬ IsSymmetricEnds`). -/
theorem not_isSymmetricEnds_intCycleOrder : ¬ IsSymmetricEnds intCycleOrder := fun ha ↦
  absurd (ha (a := 0) (b := 1) (c := 2) (by simp)) (by simp)

/-- Infinite-carrier counterexample: `intCycleOrder` on `ℤ` satisfies **B**, **C**, **D**, **F**,
and **2** and violates **A**, yet is not isomorphic to `H.quasimetricBetweenness` for any modulus
`p : ℕ`, vertex set `W : Set (ZMod p × Bool)`, and strongly connected subdigraph `H` of
`(duplicatedCycleDigraph p).induce W`. -/
theorem not_exists_duplicatedCycle_relIso_intCycle :
    IsTripleTotal intCycleOrder ∧ IsRightAsymm intCycleOrder ∧ IsStrictTriple intCycleOrder ∧
      IsFlipOrShift intCycleOrder ∧ IsInnerRightTrans intCycleOrder ∧
      ¬ IsSymmetricEnds intCycleOrder ∧
      ¬ ∃ (p : ℕ) (W : Set (ZMod p × Bool)) (H : Digraph W),
          H ≤ (duplicatedCycleDigraph p).induce W ∧ H.IsStronglyConnected ∧
          Nonempty (RelIso intCycleOrder H.quasimetricBetweenness) := by
  have hc := isStrictCycleOrder_intCycleOrder
  refine ⟨hc.isTripleTotal, hc.isRightAsymm, hc.isStrictTriple,
    isFlipOrShift_of_isCyclicShift hc.isCyclicShift, hc.isInnerRightTrans,
    not_isSymmetricEnds_intCycleOrder, ?_⟩
  rintro ⟨p, W, H, hHle, hHsc, ⟨e⟩⟩
  rcases p with _ | n
  · let toZ : ZMod 0 → ℤ := id
    have hmono : ∀ {x y : W}, Relation.ReflTransGen H.Adj x y →
        x = y ∨ toZ x.1.1 < toZ y.1.1 := fun hxy ↦ by
      induction hxy with
      | refl => exact Or.inl rfl
      | @tail u v _ huv ih =>
        have hadjZ : toZ v.1.1 = toZ u.1.1 + 1 := Digraph.induce_adj.mp (hHle huv)
        rcases ih with rfl | hlt <;> exact Or.inr (by omega)
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hlt1 := (hmono (hHsc (e 0) (e 1))).resolve_left h01
    have hlt2 := (hmono (hHsc (e 1) (e 0))).resolve_left h01.symm
    omega
  · have : NeZero (n + 1) := ⟨by omega⟩
    have : Finite ℤ := Finite.of_equiv W e.toEquiv.symm
    exact not_finite ℤ

/-- Non-degenerate 5-vertex intended-domain witness on
`W₅ = standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))`: its induced quasimetric betweenness on
`duplicatedCycleDigraph 3` has cardinality $5$, satisfies **B**, **C**, **D**, **F**, and **2**,
and simultaneously violates **A**, **E**, and **9**. -/
theorem duplicatedCycleFiveVertexWitness :
    let W₅ := standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))
    let r₅ := ((duplicatedCycleDigraph 3).induce W₅).quasimetricBetweenness
    Nat.card W₅ = 5 ∧ IsTripleTotal r₅ ∧ IsRightAsymm r₅ ∧ IsStrictTriple r₅ ∧
      IsFlipOrShift r₅ ∧ IsInnerRightTrans r₅ ∧
      ¬ IsSymmetricEnds r₅ ∧ ¬ IsCyclicShift r₅ ∧ ¬ IsPointSplit r₅ := by
  let W₅ := standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))
  let r₅ := ((duplicatedCycleDigraph 3).induce W₅).quasimetricBetweenness
  have hW₅ : CoversAllFibers W₅ := coversAllFibers_standardSubdigraphSet 3 _
  have hsc := isStronglyConnected_induce_of_coversAllFibers (by omega) hW₅
  obtain ⟨_, hb, hc, _, hd, h2, hf_raw⟩ := quasimetricBetweenness_induce_postulates (by omega) hsc
  have hf : IsFlipOrShift r₅ := isFlipOrShift_iff.mpr hf_raw
  have hnsymm := not_isSymmetricEnds_quasimetricBetweenness_induce (by omega) hW₅
  have hncyc : ¬ IsCyclicShift r₅ := fun he ↦ by
    have hv0_v1_u0 : r₅ (d33V 0) (d33V 1) d33U0 := by
      dsimp only [r₅]
      rw [quasimetricBetweenness_induce_iff_of_coversAllFibers (by omega) hW₅,
        quasimetricBetweenness_duplicatedCycleDigraph_iff (by omega)]
      exact Or.inr ⟨vVertex_ne_uVertex 0 0, rfl, by decide⟩
    have hv1_u0_v0 := he.cyclic_left hv0_v1_u0
    dsimp only [r₅] at hv1_u0_v0
    rw [quasimetricBetweenness_induce_iff_of_coversAllFibers (by omega) hW₅,
      quasimetricBetweenness_duplicatedCycleDigraph_iff (by omega), coe_d33V, coe_d33U0,
      coe_d33V, vVertex_fst, uVertex_fst, vVertex_fst] at hv1_u0_v0
    exact hv1_u0_v0.elim (isStrictCycleOrder_zmodCycleOrder 3).isStrictTriple.not_self_right
      fun h ↦ absurd h.2.1 (by decide)
  let f : Fin 5 → W₅ | 0 => d33V 0 | 1 => d33V 1 | 2 => d33V 2 | 3 => d33U0 | 4 => d33U1
  have hf_bij : Function.Bijective f := ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    by
      rintro ⟨⟨i, false | true⟩, hx⟩
      · fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
      · rcases (by simpa [W₅, mem_standardSubdigraphSet_iff] using hx : i = 0 ∨ i = 1) with
          rfl | rfl <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]⟩
  exact ⟨(Nat.card_congr (Equiv.ofBijective f hf_bij).symm).trans (Nat.card_fin 5),
    hb, hc, hd, hf, h2, hnsymm, hncyc, fun h9 ↦
      (isSymmetricEnds_or_isCyclicShift_of_bcdf9 hb hc hd hf h9).elim hnsymm hncyc⟩

end MainCharacterizationAndWitnesses

end

end Papers.arxiv_2509_11956
