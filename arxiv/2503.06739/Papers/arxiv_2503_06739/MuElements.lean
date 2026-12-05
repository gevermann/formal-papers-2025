module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, Luca
   Mesiti, "$\mu$-elements: An extension of essential elements", arXiv:2503.06739 (v1),
   https://arxiv.org/abs/2503.06739v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2503_06739.Defs

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.CompactlyGenerated.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Fundamental Properties, Preservation Results, and Counterexamples for $\mu$-Elements

This module formalizes Section 3 of Caviglia, Goswami, and Mesiti,
*$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), proving all
structural properties, concrete witnesses, relative downset/upset preservation laws,
$\kappa_a$-regularity equivalences, pseudo-complement relations, and socle bounds under standard
Lean axioms, along with genuine-carrier counterexamples and sharp repairs for the upset and
contraction claims.

## Source correspondence

Corresponds to `muel.tex` (`arXiv:2503.06739v1`), Section 3
(`\label{muel}`, lines 158--414; see `README.md#formalization-notes` for errata notes):
Remarks `\label{remuselessincheck}` (3.2), `\label{notalless}` (3.3), `\label{notallmuel}` (3.4),
3.5, 3.8, `\label{remoperations}` (3.10), `\label{remrem}` (3.12), 3.16, and 3.18; Propositions
`\label{bpmi}` (3.7), 3.9, 3.11, 3.13, 3.14, `\label{kp1}` (3.15, with `\label{pp1}` in
`Defs.lean`), `\label{pcmu}` (3.17), and 3.19.

## Formalization Notes

- Remark 3.10 (`\label{remoperations}`, line 245): $\bigwedge_p p\mathbb{Z} = 0$ in `Ideal ℤ`
  refutes essentiality only, since `0 = ⊥` is always a $\mu$-element (`isMuElement_bot`,
  `isMuElement_span_prime_int_and_iInf_eq_bot`); arbitrary-meet non-closure for $\mu$-elements is
  witnessed instead in `TopologicalSpace.Opens (Fin 3 × ℕ)`
  (`exists_iInf_isMuElement_not_isMuElement`).
- Proposition 3.11 (lines 259--261) and Proposition 3.13 (lines 268--287): counterexamples and
  sharp repairs (`exists_opens_isMuElementUp_and_not_isMuElementUp_of_le`,
  `IsMuElementUp.of_le_of_isMuClosed`, `exists_injective_quantaleHom_not_isMuElement_contraction`,
  `QuantaleHom.isMuElement_contraction`, `QuantaleHom.isMuElement_of_map_inf`).
- Proposition 3.19 (lines 398--413): properness excludes `⊥` (`sInf_ne_bot_isMuElement_le_socle`,
  `socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement`), and both cited `[Cal00]` theorems
  require modularity; non-modular compactly generated counterexamples are formalized in
  `Papers/arxiv_2503_06739/SocleCounterexamples.lean`.

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Order Isomorphism Invariance and Refined Binary Criterion -/

/-- Under `MultiplicativeLattice.OfFrame`, `IsMuElement` agrees with the underlying lattice. -/
theorem isMuElement_ofFrame_iff {L : Type*} [CompleteLattice L]
    {x : MultiplicativeLattice.OfFrame L} : IsMuElement x ↔ IsMuElement x.of :=
  (OrderIso.isMuElement_iff MultiplicativeLattice.OfFrame.orderIso (x := x)).symm

/-- Refined binary characterization restricting to pairwise incomparable elements $\neq a$. -/
theorem isMuElement_iff_forall_two_incomparable_ne {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    {a : L} : IsMuElement a ↔ ∀ y z : L, ¬ y ≤ z → ¬ z ≤ y → y ≠ a → z ≠ a →
      y ⊓ z ≠ ⊥ → a ⊓ y ≠ ⊥ → a ⊓ z ≠ ⊥ → a ⊓ (y ⊓ z) ≠ ⊥ := by
  rw [isMuElement_iff_forall_two]
  refine ⟨fun ha y z _ _ _ _ ↦ ha y z, fun h y z hyz hay haz ↦ ?_⟩
  by_cases hy_le : y ≤ z
  · rwa [inf_eq_left.mpr hy_le]
  · by_cases hz_le : z ≤ y
    · rwa [inf_eq_right.mpr hz_le]
    · by_cases hya : y = a
      · rwa [hya, ← inf_assoc, inf_idem]
      · by_cases hza : z = a
        · rwa [hza, inf_comm y a, ← inf_assoc, inf_idem]
        · exact h y z hy_le hz_le hya hza hyz hay haz

/-! ### Canonical Classes of $\mu$-Elements and Binary Meets -/

/-- The bottom element of any bounded meet-semilattice is a $\mu$-element. -/
theorem isMuElement_bot {L : Type*} [SemilatticeInf L] [BoundedOrder L] : IsMuElement (⊥ : L) :=
  isMuElement_iff_forall_two.mpr fun y _ _ hbot _ ↦ absurd (bot_inf_eq y) hbot

/-- Every element is essential in its own principal downset $a^\downarrow$. -/
theorem isEssentialDown_self {L : Type*} [SemilatticeInf L] [OrderBot L] (a : L) :
    IsEssentialDown a a := by
  rw [isEssentialDown_def]; exact ⟨le_rfl, isEssentialElement_top (L := Set.Iic a)⟩

/-- Every element is a $\mu$-element in its own principal downset $a^\downarrow$. -/
theorem isMuElementDown_self {L : Type*} [SemilatticeInf L] [OrderBot L] (a : L) :
    IsMuElementDown a a := (isEssentialDown_self a).isMuElementDown

/-- Relative $\mu$-elementhood in $\top^\downarrow$ coincides with ambient $\mu$-elementhood. -/
theorem isMuElementDown_top_iff {L : Type*} [SemilatticeInf L] [BoundedOrder L] {a : L} :
    IsMuElementDown a ⊤ ↔ IsMuElement a := by
  simp [isMuElementDown_iff_forall_two, isMuElement_iff_forall_two]

/-- The top element of any bounded meet-semilattice is a $\mu$-element. -/
theorem isMuElement_top {L : Type*} [SemilatticeInf L] [BoundedOrder L] : IsMuElement (⊤ : L) :=
  isMuElementDown_top_iff.mp (isMuElementDown_self ⊤)

/-- Every nonzero element of an integral quantale domain is an essential element. -/
theorem isEssentialElement_of_isDomain {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    (hdom : MultiplicativeLattice.IsDomain L) {x : L} (hx : x ≠ ⊥) : IsEssentialElement x :=
  isEssentialElement_iff.mpr fun y hy hinf ↦
    (MultiplicativeLattice.isDomain_iff.mp hdom x y
      (eq_bot_iff.mpr ((MultiplicativeLattice.mul_le_inf x y).trans hinf.le))).elim hx hy

/-- Every element in an integral quantale domain is a $\mu$-element. -/
theorem isMuElement_of_isDomain {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    (hdom : MultiplicativeLattice.IsDomain L) (x : L) : IsMuElement x := by
  by_cases hx : x = ⊥
  · exact hx ▸ isMuElement_bot
  · exact (isEssentialElement_of_isDomain hdom hx).isMuElement

/-- A nonzero maximal element above all proper elements of $L$ is essential. -/
theorem IsQuasiLocalWith.isEssentialElement {L : Type*} [CompleteLattice L] {m : L}
    (hm : MultiplicativeLattice.IsQuasiLocalWith L m) (hne : m ≠ ⊥) : IsEssentialElement m := by
  rw [isEssentialElement_iff]; intro y hy
  by_cases hytop : y = ⊤
  · subst hytop; simpa using hne
  · rwa [inf_eq_right.mpr ((MultiplicativeLattice.isQuasiLocalWith_iff.mp hm).2 y
      (MultiplicativeLattice.isProper_iff.mpr (lt_top_iff_ne_top.mpr hytop)))]

/-- A maximal element above all proper elements of a complete lattice is a $\mu$-element. -/
theorem IsQuasiLocalWith.isMuElement {L : Type*} [CompleteLattice L] {m : L}
    (hm : MultiplicativeLattice.IsQuasiLocalWith L m) : IsMuElement m := by
  by_cases hne : m = ⊥
  · exact hne ▸ isMuElement_bot
  · exact (IsQuasiLocalWith.isEssentialElement hm hne).isMuElement

/-- The unique maximal element of a quasi-local complete lattice with compact top is a
$\mu$-element. -/
theorem isMuElement_of_isQuasiLocal {L : Type*} [CompleteLattice L]
    (htop : IsCompactElement (⊤ : L)) (hloc : MultiplicativeLattice.IsQuasiLocal L) {m : L}
    (hm : MultiplicativeLattice.IsMaximal m) : IsMuElement m := by
  refine IsQuasiLocalWith.isMuElement (MultiplicativeLattice.isQuasiLocalWith_iff.mpr ⟨hm, ?_⟩)
  intro x hx
  obtain ⟨m', hm', hxm'⟩ := MultiplicativeLattice.exists_isMaximal_le htop hx
  obtain ⟨_, _, huniq⟩ := MultiplicativeLattice.isQuasiLocal_iff.mp hloc
  exact ((huniq m' hm').trans (huniq m hm).symm) ▸ hxm'

/-- The binary meet of two $\mu$-elements in a bounded meet-semilattice is a $\mu$-element. -/
theorem IsMuElement.inf {L : Type*} [SemilatticeInf L] [BoundedOrder L] {a b : L}
    (ha : IsMuElement a) (hb : IsMuElement b) : IsMuElement (a ⊓ b) := by
  rw [isMuElement_iff_forall_two] at ha hb ⊢
  intro x₁ x₂ hx₁₂ hab₁ hab₂
  have hb₁₂ : b ⊓ (x₁ ⊓ x₂) ≠ ⊥ := hb x₁ x₂ hx₁₂
    (fun h ↦ hab₁ (by rw [inf_assoc, h, inf_bot_eq]))
    (fun h ↦ hab₂ (by rw [inf_assoc, h, inf_bot_eq]))
  have hmeet : (b ⊓ x₁) ⊓ (b ⊓ x₂) = b ⊓ (x₁ ⊓ x₂) := by ac_rfl
  have hres := ha (b ⊓ x₁) (b ⊓ x₂) (hmeet.symm ▸ hb₁₂)
    (by rwa [← inf_assoc]) (by rwa [← inf_assoc])
  rwa [hmeet, ← inf_assoc] at hres

/-! ### Concrete Witnesses Separating Essential Elements, $\mu$-Elements, and Operations -/

private lemma ideal_ne_bot_of_mem {R : Type*} [Semiring R] {I : Ideal R} {x : R}
    (hx : x ∈ I) (hx0 : x ≠ 0) : I ≠ ⊥ := fun h ↦ hx0 (Ideal.mem_bot.mp (h ▸ hx))

private lemma six_mem_of_span_three_inf_ne_bot {I : Ideal (ZMod 12)}
    (h : Ideal.span {(3 : ZMod 12)} ⊓ I ≠ ⊥) : (6 : ZMod 12) ∈ I := by
  have hcases : ∀ r : ZMod 12,
      (3 : ZMod 12) * r = 0 ∨ (3 : ZMod 12) * r = 6 ∨ (2 : ZMod 12) * ((3 : ZMod 12) * r) = 6 := by
    decide
  by_contra h6
  refine h (eq_bot_iff.mpr fun a ⟨ha3, ha_mem⟩ ↦ Ideal.mem_bot.mpr ?_)
  by_contra ha0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha3
  rcases hcases r with h0 | h6' | h6'
  · exact ha0 h0
  · exact h6 (h6' ▸ ha_mem)
  · exact h6 (h6' ▸ I.mul_mem_left 2 ha_mem)

/-- In `Ideal (ZMod 12)`, the principal ideal `(3)` is a $\mu$-element. -/
theorem isMuElement_span_three_zmod12 : IsMuElement (Ideal.span {(3 : ZMod 12)}) :=
  isMuElement_iff_forall_two.mpr fun _ _ _ hxy hxz ↦ ideal_ne_bot_of_mem
    ⟨Ideal.mem_span_singleton.mpr ⟨2, by decide⟩,
     six_mem_of_span_three_inf_ne_bot hxy, six_mem_of_span_three_inf_ne_bot hxz⟩ (by decide)

/-- In `Ideal (ZMod 12)`, the principal ideal `(3)` is not essential since `(3) ⊓ (4) = ⊥`. -/
theorem not_isEssentialElement_span_three_zmod12 :
    ¬ IsEssentialElement (Ideal.span {(3 : ZMod 12)}) := by
  rw [isEssentialElement_iff]; push Not
  refine ⟨Ideal.span {(4 : ZMod 12)},
    ideal_ne_bot_of_mem (Ideal.mem_span_singleton_self 4) (by decide), eq_bot_iff.mpr ?_⟩
  rintro a ⟨ha3, ha4⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha3
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ha4
  have h4a : (4 : ZMod 12) * a = 0 := by rw [hr, ← mul_assoc]; exact zero_mul r
  have h3a : (3 : ZMod 12) * a = 0 := by rw [hs, ← mul_assoc]; exact zero_mul s
  rw [Ideal.mem_bot, show a = (4 : ZMod 12) * a - (3 : ZMod 12) * a by ring, h4a, h3a, sub_self]

/-- Every singleton subset of $X$ is an atom in `Set X` and hence a $\mu$-element. -/
theorem isMuElement_singleton {X : Type*} (x : X) : IsMuElement ({x} : Set X) :=
  IsAtom.isMuElement (Set.isAtom_singleton x)

/-- In `Set X` for nontrivial $X$, no singleton subset is an essential element. -/
theorem not_isEssentialElement_singleton {X : Type*} [Nontrivial X] (x : X) :
    ¬ IsEssentialElement ({x} : Set X) := by
  rw [isEssentialElement_iff]; push Not
  obtain ⟨y, hyx⟩ := exists_ne x
  refine ⟨{y}, Set.singleton_ne_empty y, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro z ⟨rfl, rfl⟩; exact hyx rfl

/-- In `Ideal (ZMod 30)`, the principal ideal `(2)` is not a $\mu$-element. -/
theorem not_isMuElement_span_two_zmod30 : ¬ IsMuElement (Ideal.span {(2 : ZMod 30)}) := by
  rw [isMuElement_iff_forall_two]; push Not
  refine ⟨Ideal.span {(3 : ZMod 30)}, Ideal.span {(5 : ZMod 30)},
    ideal_ne_bot_of_mem (x := 15) ⟨Ideal.mem_span_singleton.mpr ⟨5, by decide⟩,
      Ideal.mem_span_singleton.mpr ⟨3, by decide⟩⟩ (by decide),
    ideal_ne_bot_of_mem (x := 6) ⟨Ideal.mem_span_singleton.mpr ⟨3, by decide⟩,
      Ideal.mem_span_singleton.mpr ⟨2, by decide⟩⟩ (by decide),
    ideal_ne_bot_of_mem (x := 10) ⟨Ideal.mem_span_singleton.mpr ⟨5, by decide⟩,
      Ideal.mem_span_singleton.mpr ⟨2, by decide⟩⟩ (by decide), eq_bot_iff.mpr ?_⟩
  rintro a ⟨ha2, ha3, ha5⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha2
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ha3
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha5
  have h15a : (15 : ZMod 30) * a = 0 := by rw [hr, ← mul_assoc]; exact zero_mul r
  have h10a : (10 : ZMod 30) * a = 0 := by rw [hs, ← mul_assoc]; exact zero_mul s
  have h6a : (6 : ZMod 30) * a = 0 := by rw [ht, ← mul_assoc]; exact zero_mul t
  have ha_eq : a = (15 : ZMod 30) * a + (6 : ZMod 30) * a - 2 * ((10 : ZMod 30) * a) := by ring
  rw [Ideal.mem_bot, ha_eq, h15a, h6a, h10a]; ring

/-- In `Ideal ℤ`, every prime ideal `pℤ` is an essential element (hence a $\mu$-element), yet the
infimum $\bigwedge_p p\mathbb{Z}$ over all primes $p$ equals $\bot$, where $\bot$ is not essential
even though $\bot$ is vacuously a $\mu$-element. -/
theorem isMuElement_span_prime_int_and_iInf_eq_bot :
    (∀ p : Nat.Primes, IsEssentialElement (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ))) ∧
      (∀ p : Nat.Primes, IsMuElement (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ))) ∧
      (⨅ p : Nat.Primes, Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)) = ⊥ ∧
      ¬ IsEssentialElement (⨅ p : Nat.Primes, Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)) := by
  have hdom : MultiplicativeLattice.IsDomain (Ideal ℤ) :=
    (Ideal.isDomain_iff_multiplicativeLatticeIsDomain (R := ℤ)).mp inferInstance
  have hess : ∀ p : Nat.Primes, IsEssentialElement (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)) := by
    intro p
    refine isEssentialElement_of_isDomain hdom (ideal_ne_bot_of_mem
      (Ideal.mem_span_singleton_self ((p : ℕ) : ℤ)) ?_)
    exact Int.natCast_ne_zero.mpr p.prop.ne_zero
  have hiInf : (⨅ p : Nat.Primes, Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)) = ⊥ := by
    refine eq_bot_iff.mpr fun a ha ↦ Ideal.mem_bot.mpr ?_
    by_contra ha0
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    have hmem : a ∈ Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ) :=
      Ideal.mem_iInf.mp ha ⟨p, hp_prime⟩
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    have hdvd : p ∣ a.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd) (by omega)
  refine ⟨hess, fun p ↦ (hess p).isMuElement, hiInf, ?_⟩
  rw [hiInf]
  exact fun hbot ↦ hbot.ne_bot rfl

/-- In `TopologicalSpace.Opens (Fin 3 × ℕ)` with the discrete-by-cofinite topology, the open sets
`U n := {p | p.2 ≠ n ∨ p.1 = 0 ∨ p.1 = 1}` are essential $\mu$-elements whose countable infimum
`{0, 1} × ℕ` is not a $\mu$-element, showing that arbitrary meets of $\mu$-elements need not be
$\mu$-elements. -/
theorem exists_iInf_isMuElement_not_isMuElement :
    ∃ (X : Type) (_ : TopologicalSpace X) (U : ℕ → TopologicalSpace.Opens X),
      (∀ n : ℕ, IsEssentialElement (U n)) ∧ (∀ n : ℕ, IsMuElement (U n)) ∧
        ¬ IsMuElement (⨅ n : ℕ, U n) := by
  let topProd : TopologicalSpace (Fin 3 × ℕ) :=
    { IsOpen := fun S ↦ ∀ i : Fin 3,
        (∃ m : ℕ, (i, m) ∈ S) → {m : ℕ | (i, m) ∉ S}.Finite
      isOpen_univ := fun _ _ ↦ by simp
      isOpen_inter := fun S T hS hT i ⟨m, hmS, hmT⟩ ↦
        ((hS i ⟨m, hmS⟩).union (hT i ⟨m, hmT⟩)).subset fun k hk ↦ by
          simp only [Set.mem_inter_iff, not_and_or] at hk; exact hk
      isOpen_sUnion := fun F hF i ⟨m, S, hSF, hmS⟩ ↦
        (hF S hSF i ⟨m, hmS⟩).subset fun k hk hkS ↦ hk ⟨S, hSF, hkS⟩ }
  let _ : TopologicalSpace (Fin 3 × ℕ) := topProd
  let U : ℕ → TopologicalSpace.Opens (Fin 3 × ℕ) := fun n ↦
    ⟨{p | p.2 ≠ n ∨ p.1 = 0 ∨ p.1 = 1}, fun i _ ↦
      (Set.finite_singleton n).subset fun k hk ↦ by
        by_contra hkn; exact hk (Or.inl hkn)⟩
  have hcyl (a b : Fin 3) :
      topProd.IsOpen {p : Fin 3 × ℕ | p.1 = a ∨ p.1 = b} := by
    intro i ⟨_, hm⟩
    have hnot : {m : ℕ | (i, m) ∉ {p : Fin 3 × ℕ | p.1 = a ∨ p.1 = b}} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hk ↦ hk hm
    rw [hnot]; exact Set.finite_empty
  have hess : ∀ n : ℕ, IsEssentialElement (U n) := fun n ↦ by
    rw [isEssentialElement_iff]
    intro V hV hbot
    obtain ⟨⟨i, m⟩, hmV⟩ := Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      hV (TopologicalSpace.Opens.ext hempty)
    obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff
      ((V.isOpen i ⟨m, hmV⟩).union (Set.finite_singleton n))).nonempty
    have hkn : k ≠ n := fun h ↦ hk.2 (Or.inr h)
    have hkV : (i, k) ∈ (V : Set (Fin 3 × ℕ)) := by
      by_contra hnot; exact hk.2 (Or.inl hnot)
    exact (hbot ▸ ⟨Or.inl hkn, hkV⟩ :
      (i, k) ∈ (⊥ : TopologicalSpace.Opens (Fin 3 × ℕ)))
  refine ⟨Fin 3 × ℕ, topProd, U, hess, fun n ↦ (hess n).isMuElement, ?_⟩
  rw [isMuElement_iff_forall_two]; push Not
  let V₁ : TopologicalSpace.Opens (Fin 3 × ℕ) := ⟨{p | p.1 = 0 ∨ p.1 = 2}, hcyl 0 2⟩
  let V₂ : TopologicalSpace.Opens (Fin 3 × ℕ) := ⟨{p | p.1 = 1 ∨ p.1 = 2}, hcyl 1 2⟩
  let W : TopologicalSpace.Opens (Fin 3 × ℕ) := ⟨{p | p.1 = 0 ∨ p.1 = 1}, hcyl 0 1⟩
  have hiInf_eq : (⨅ n : ℕ, U n) = W :=
    le_antisymm (fun ⟨_, m⟩ hp ↦ (iInf_le U m hp).resolve_left (not_not.mpr rfl))
      (le_iInf fun _ _ hp ↦ Or.inr hp)
  rw [hiInf_eq]
  refine ⟨V₁, V₂, ?_, ?_, ?_, ?_⟩
  · intro h; exact (h ▸ ⟨Or.inr rfl, Or.inr rfl⟩ :
      ((2 : Fin 3), 0) ∈ (⊥ : TopologicalSpace.Opens (Fin 3 × ℕ)))
  · intro h; exact (h ▸ ⟨Or.inl rfl, Or.inl rfl⟩ :
      ((0 : Fin 3), 0) ∈ (⊥ : TopologicalSpace.Opens (Fin 3 × ℕ)))
  · intro h; exact (h ▸ ⟨Or.inr rfl, Or.inl rfl⟩ :
      ((1 : Fin 3), 0) ∈ (⊥ : TopologicalSpace.Opens (Fin 3 × ℕ)))
  · apply TopologicalSpace.Opens.ext; ext ⟨i, _⟩
    change (i = 0 ∨ i = 1) ∧ ((i = 0 ∨ i = 2) ∧ (i = 1 ∨ i = 2)) ↔ False
    fin_cases i <;> simp

/-- If $(A \cap B)$ is nonempty with $x \in A \setminus B$ and $y \in B \setminus A$, then
$\{x\}$ and $\{y\}$ are $\mu$-elements whose join $\{x, y\}$ is not a $\mu$-element in `Set X`. -/
theorem not_isMuElement_pair_of_mem_sdiff {X : Type*} {A B : Set X} {x y : X}
    (hAB : (A ∩ B).Nonempty) (hxA : x ∈ A) (hxB : x ∉ B) (hyB : y ∈ B) (hyA : y ∉ A) :
    IsMuElement ({x} : Set X) ∧ IsMuElement ({y} : Set X) ∧ ¬ IsMuElement ({x, y} : Set X) := by
  refine ⟨isMuElement_singleton x, isMuElement_singleton y, ?_⟩
  rw [isMuElement_iff_forall_two]; push Not
  refine ⟨A, B, Set.nonempty_iff_ne_empty.mp hAB,
    Set.nonempty_iff_ne_empty.mp ⟨x, Or.inl rfl, hxA⟩,
    Set.nonempty_iff_ne_empty.mp ⟨y, Or.inr rfl, hyB⟩,
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro z ⟨rfl | rfl, hzA, hzB⟩
  · exact hxB hzB
  · exact hyA hzA

/-- In `Set (Fin 3)`, `{0, 1}` is not a $\mu$-element. -/
theorem not_isMuElement_pair_zero_one_fin3 : ¬ IsMuElement ({0, 1} : Set (Fin 3)) :=
  (not_isMuElement_pair_of_mem_sdiff (A := {0, 2}) (B := {1, 2}) (x := 0) (y := 1)
    ⟨2, by simp⟩ (by simp) (by decide) (by simp) (by decide)).2.2

/-- Binary joins of $\mu$-elements need not be $\mu$-elements in `Set (Fin 3)`. -/
theorem isMuElement_singleton_and_not_isMuElement_sup_fin3 :
    IsMuElement ({0} : Set (Fin 3)) ∧ IsMuElement ({1} : Set (Fin 3)) ∧
      ¬ IsMuElement (({0} : Set (Fin 3)) ⊔ {1}) :=
  ⟨isMuElement_singleton 0, isMuElement_singleton 1,
    (by ext i; simp [or_comm] : (({0} : Set (Fin 3)) ⊔ {1}) = {0, 1}) ▸
      not_isMuElement_pair_zero_one_fin3⟩

/-- Complements of atoms (and coatoms) need not be $\mu$-elements in `Set (Fin 3)`. -/
theorem isAtom_singleton_and_not_isMuElement_compl_fin3 :
    IsAtom ({0} : Set (Fin 3)) ∧ IsMuElement ({0} : Set (Fin 3)) ∧
      IsCoatom ({0} : Set (Fin 3))ᶜ ∧ ¬ IsMuElement ({0} : Set (Fin 3))ᶜ := by
  refine ⟨Set.isAtom_singleton 0, isMuElement_singleton 0,
    isAtom_compl.mp (by simpa using Set.isAtom_singleton (0 : Fin 3)), ?_⟩
  rw [show ({0} : Set (Fin 3))ᶜ = {1, 2} by ext i; fin_cases i <;> decide]
  exact (not_isMuElement_pair_of_mem_sdiff (A := {0, 1}) (B := {0, 2}) (x := 1) (y := 2)
    ⟨0, by simp⟩ (by simp) (by decide) (by simp) (by decide)).2.2

/-- Strict upper bounds of $\mu$-elements need not be $\mu$-elements in `Set (Fin 3)`. -/
theorem exists_lt_isMuElement_not_isMuElement_fin3 :
    ({1} : Set (Fin 3)) < {1, 2} ∧ IsMuElement ({1} : Set (Fin 3)) ∧
      ¬ IsMuElement ({1, 2} : Set (Fin 3)) := by
  refine ⟨lt_of_le_of_ne (fun i hi ↦ Or.inl (Set.mem_singleton_iff.mp hi)) fun h ↦ ?_,
    isMuElement_singleton 1, (not_isMuElement_pair_of_mem_sdiff (A := {0, 1}) (B := {0, 2})
      (x := 1) (y := 2) ⟨0, by simp⟩ (by simp) (by decide) (by simp) (by decide)).2.2⟩
  have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ by simp
  simp at h2

private lemma isMuElementUp_pair_singleton {X : Type*} {a b : X} (hab : a ≠ b) :
    IsMuElementUp ({a, b} : Set X) {a} := by
  rw [isMuElementUp_iff_forall_two]
  refine ⟨fun x hx ↦ Or.inl (Set.mem_singleton_iff.mp hx), fun y z hay haz _ hxy hxz hbot ↦ ?_⟩
  have mem_b {w : Set X} (haw : {a} ≤ w) (hne : ({a, b} : Set X) ⊓ w ≠ {a}) : b ∈ w := by
    by_contra hbw
    refine hne (Set.ext fun t ↦ ⟨fun ⟨htab, htw⟩ ↦ Set.mem_singleton_iff.mpr
      (htab.resolve_right fun htb ↦ hbw (htb ▸ htw)), fun hta ↦ ?_⟩)
    rw [Set.mem_singleton_iff.mp hta]; exact ⟨Or.inl rfl, haw rfl⟩
  have hb_mem : b ∈ ({a} : Set X) := hbot ▸ ⟨Or.inr rfl, mem_b hay hxy, mem_b haz hxz⟩
  exact hab (Set.mem_singleton_iff.mp hb_mem).symm

/-- Relative upset $\mu$-elements need not be ambient $\mu$-elements in `Set (Fin 3)`. -/
theorem isMuElementUp_and_not_isMuElement_fin3 :
    IsMuElementUp ({1, 2} : Set (Fin 3)) {1} ∧ ¬ IsMuElement ({1, 2} : Set (Fin 3)) :=
  ⟨isMuElementUp_pair_singleton (by decide), exists_lt_isMuElement_not_isMuElement_fin3.2.2⟩

/-! ### Intermediate Upsets vs. Downsets: Counterexample and Sharp Repair -/

/-- Unconditional restriction to intermediate downsets: if $a \leadsto_\mu c^\downarrow$ and
$a \le d \le c$, then $a \leadsto_\mu d^\downarrow$. -/
theorem IsMuElementDown.of_le {L : Type*} [SemilatticeInf L] [OrderBot L] {a c d : L}
    (hac : IsMuElementDown a c) (had : a ≤ d) (hdc : d ≤ c) : IsMuElementDown a d := by
  rw [isMuElementDown_iff_forall_two] at hac ⊢
  exact ⟨had, fun y z hyd hzd ↦ hac.2 y z (hyd.trans hdc) (hzd.trans hdc)⟩

/-- If $c \le d \le a$, $a \leadsto_\mu c^\uparrow$, and $d$ is $\mu$-closed in $c^\uparrow$,
then $a$ is essential in $d^\uparrow$. -/
theorem IsMuElementUp.isEssentialUp_of_isMuClosed {L : Type*} [SemilatticeInf L] [OrderTop L]
    {a c d : L} (hcd : c ≤ d) (hda : d ≤ a) (ha : IsMuElementUp a c)
    (hd : IsMuClosed (⟨d, hcd⟩ : Set.Ici c)) : IsEssentialUp a d := by
  rw [isEssentialUp_iff]; refine ⟨hda, fun y hdy hyd hbot ↦ ?_⟩
  rw [isMuElementUp_def] at ha; rcases ha with ⟨hca, ha_mu⟩
  let y' : Set.Ici c := ⟨y, hcd.trans hdy⟩
  have hdown : IsMuElementDown (⟨a, hca⟩ ⊓ y') y' := ha_mu.isMuElementDown_inf y'
  rw [show (⟨a, hca⟩ ⊓ y' : Set.Ici c) = ⟨d, hcd⟩ from Subtype.ext hbot] at hdown
  exact hyd (congrArg Subtype.val (isMuClosed_iff.mp hd y' hdown)).symm

/-- Sharp repair for intermediate upsets: if $c \le d \le a$, $a \leadsto_\mu c^\uparrow$, and $d$
is $\mu$-closed in $c^\uparrow$, then $a \leadsto_\mu d^\uparrow$. -/
theorem IsMuElementUp.of_le_of_isMuClosed {L : Type*} [SemilatticeInf L] [OrderTop L]
    {a c d : L} (hcd : c ≤ d) (hda : d ≤ a) (ha : IsMuElementUp a c)
    (hd : IsMuClosed (⟨d, hcd⟩ : Set.Ici c)) : IsMuElementUp a d :=
  (IsMuElementUp.isEssentialUp_of_isMuClosed hcd hda ha hd).isMuElementUp

@[instance_reducible]
private def pointedFin4Top : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ (0 : Fin 4) ∈ U
  isOpen_univ := Or.inr trivial
  isOpen_inter _ _ hU hV := by
    rcases hU with rfl | h0U
    · exact Or.inl (Set.empty_inter _)
    · rcases hV with rfl | h0V
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr ⟨h0U, h0V⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U.Nonempty
    · obtain ⟨U, hUS, x, hxU⟩ := hne
      rcases hS U hUS with rfl | h0U
      · exact False.elim hxU
      · exact Or.inr ⟨U, hUS, h0U⟩
    · push Not at hne
      refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨U, hUS, hxU⟩ ↦ ?_)
      rw [hne U hUS] at hxU; exact hxU

/-- Topological-frame counterexample to unconditional intermediate-upset restriction. -/
theorem exists_opens_isMuElementUp_and_not_isMuElementUp_of_le :
    ∃ (X : Type) (_ : TopologicalSpace X) (a c d : TopologicalSpace.Opens X),
      c ≤ d ∧ d ≤ a ∧ IsMuElementUp a c ∧ ¬ IsMuElementUp a d := by
  refine ⟨Fin 4, pointedFin4Top, ?_⟩
  let _ : TopologicalSpace (Fin 4) := pointedFin4Top
  have hne0 {k : Fin 4} (hk : k ≠ 0) {u : TopologicalSpace.Opens (Fin 4)}
      (hku : k ∈ (u : Set (Fin 4))) : u ≠ ⟨{0}, Or.inr rfl⟩ := fun h ↦
    hk (Set.mem_singleton_iff.mp ((congrArg (fun v : TopologicalSpace.Opens (Fin 4) ↦
      k ∈ (v : Set (Fin 4))) h).mp hku))
  refine ⟨⟨{0, 1, 2}, Or.inr (by simp)⟩, ⊥, ⟨{0}, Or.inr rfl⟩, bot_le,
    fun i hi ↦ Or.inl (Set.mem_singleton_iff.mp hi), ?_, ?_⟩
  · refine IsEssentialUp.isMuElementUp (isEssentialUp_iff.mpr ⟨bot_le, fun y _ hy0 hbot ↦ ?_⟩)
    rcases y.isOpen with hy_empty | h0y
    · exact hy0 (TopologicalSpace.Opens.ext hy_empty)
    · exact (hbot ▸ ⟨Or.inl rfl, h0y⟩ : (0 : Fin 4) ∈ (⊥ : TopologicalSpace.Opens (Fin 4)))
  · rw [isMuElementUp_iff_forall_two]; push Not; intro _
    refine ⟨⟨{0, 1, 3}, Or.inr (by simp)⟩, ⟨{0, 2, 3}, Or.inr (by simp)⟩,
      fun i hi ↦ Or.inl (Set.mem_singleton_iff.mp hi),
      fun i hi ↦ Or.inl (Set.mem_singleton_iff.mp hi),
      hne0 (k := 3) (by decide) ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩,
      hne0 (k := 1) (by decide) ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩,
      hne0 (k := 2) (by decide) ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, ?_⟩
    apply TopologicalSpace.Opens.ext; ext i
    change i ∈ ({0, 1, 2} : Set (Fin 4)) ∩ ({0, 1, 3} ∩ {0, 2, 3}) ↔ i ∈ ({0} : Set (Fin 4))
    fin_cases i <;> simp

/-- In general frames, $a \leadsto_\mu c^\uparrow$ and $c \le d \le a$ do not imply
$a \leadsto_\mu d^\uparrow$. -/
theorem not_forall_isMuElementUp_of_le_frame :
    ¬ ∀ (L : Type) [Order.Frame L] (a c d : L),
      IsMuElementUp a c → c ≤ d → d ≤ a → IsMuElementUp a d := by
  intro hall
  obtain ⟨X, hT, a, c, d, hcd, hda, hac, hnad⟩ :=
    exists_opens_isMuElementUp_and_not_isMuElementUp_of_le
  exact hnad (@hall (@TopologicalSpace.Opens X hT) _ a c d hac hcd hda)

/-! ### Contractions Along Injective Quantale Homomorphisms: Sharp Repairs and Counterexample -/

/-- Sharp contraction preservation when $\varphi$ is injective and $\varphi^{-1}$ reflects nonzero
elements. -/
theorem QuantaleHom.isMuElement_contraction {L L' : Type*} [CompleteLattice L] [MulOneClass L]
    [CompleteLattice L'] [MulOneClass L'] {φ : QuantaleHom L L'} (hφ : Function.Injective φ)
    (hker : ∀ z : L', z ≠ ⊥ → φ.contraction z ≠ ⊥) {y : L'} (hy : IsMuElement y) :
    IsMuElement (φ.contraction y) := by
  rw [isMuElement_iff_forall_two] at hy ⊢
  intro x₁ x₂ hx₁₂ hxx₁ hxx₂
  have hφ₁₂ : φ x₁ ⊓ φ x₂ ≠ ⊥ := fun hbot ↦
    hx₁₂ ((φ.map_eq_bot_iff hφ).mp (eq_bot_iff.mpr ((φ.map_le_inf x₁ x₂).trans hbot.le)))
  have hy_ne {w : L} (hw : φ.contraction y ⊓ w ≠ ⊥) : y ⊓ φ w ≠ ⊥ := fun hbot ↦
    hw ((φ.map_eq_bot_iff hφ).mp (eq_bot_iff.mpr
      (((φ.map_le_inf _ _).trans (inf_le_inf_right (φ w) (φ.apply_contraction_le y))).trans
        hbot.le)))
  have hcz := hker _ (hy (φ x₁) (φ x₂) hφ₁₂ (hy_ne hxx₁) (hy_ne hxx₂))
  rwa [φ.contraction_inf, φ.contraction_inf, φ.contraction_apply_eq_self hφ,
    φ.contraction_apply_eq_self hφ] at hcz

/-- Sharp contraction preservation on the image of a meet-preserving injective `QuantaleHom`. -/
theorem QuantaleHom.isMuElement_of_map_inf {L L' : Type*} [CompleteLattice L] [MulOneClass L]
    [CompleteLattice L'] [MulOneClass L'] {φ : QuantaleHom L L'} (hφ : Function.Injective φ)
    (hinf : ∀ u v : L, φ (u ⊓ v) = φ u ⊓ φ v) {x : L} (hx : IsMuElement (φ x)) :
    IsMuElement x := by
  rw [isMuElement_iff_forall_two] at hx ⊢
  intro x₁ x₂ hx₁₂ hxx₁ hxx₂
  have hne {u v : L} (h : u ⊓ v ≠ ⊥) : φ u ⊓ φ v ≠ ⊥ := by
    rw [← hinf]; exact (φ.map_eq_bot_iff hφ).not.mpr h
  have hres := hx (φ x₁) (φ x₂) (hne hx₁₂) (hne hxx₁) (hne hxx₂)
  rw [← hinf, ← hinf] at hres
  exact fun h ↦ hres (h ▸ φ.map_bot)

@[instance_reducible]
private def alexandrovFin4Top : TopologicalSpace (Fin 4) where
  IsOpen U := (2 : Fin 4) ∈ U → (3 : Fin 4) ∈ U
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h2 := ⟨hU h2.1, hV h2.2⟩
  isOpen_sUnion _ hS := fun ⟨U, hUS, h2U⟩ ↦ ⟨U, hUS, hS U hUS h2U⟩

private def collapseFin4To3 : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- Counterexample showing that for an injective (even binary-meet-preserving) quantale
homomorphism $\varphi : L \to L'$ between integral commutative quantales, the contraction
$\varphi^{-1}(y)$ of an essential $\mu$-element $y \in L'$ need not be a $\mu$-element in $L$. -/
theorem exists_injective_quantaleHom_not_isMuElement_contraction :
    ∃ (L L' : Type) (_ : CommMonoid L) (_ : CompleteLattice L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CommMonoid L') (_ : CompleteLattice L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : QuantaleHom L L') (y : L'),
      Function.Injective φ ∧ (∀ u v : L, φ (u ⊓ v) = φ u ⊓ φ v) ∧
        IsEssentialElement y ∧ IsMuElement y ∧ ¬ IsMuElement (φ.contraction y) := by
  let _ : TopologicalSpace (Fin 4) := alexandrovFin4Top
  refine ⟨MultiplicativeLattice.OfFrame (Set (Fin 3)),
    MultiplicativeLattice.OfFrame (TopologicalSpace.Opens (Fin 4)),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let φ : QuantaleHom (MultiplicativeLattice.OfFrame (Set (Fin 3)))
      (MultiplicativeLattice.OfFrame (TopologicalSpace.Opens (Fin 4))) :=
    { toFun := fun s ↦ ⟨⟨collapseFin4To3 ⁻¹' s.of, fun h2 ↦ h2⟩⟩
      map_sSup' := fun S ↦ MultiplicativeLattice.OfFrame.ext (TopologicalSpace.Opens.ext (by
        rw [MultiplicativeLattice.OfFrame.of_sSup, MultiplicativeLattice.OfFrame.of_sSup]
        ext i; simp [collapseFin4To3]))
      map_one' := MultiplicativeLattice.OfFrame.ext (TopologicalSpace.Opens.ext rfl)
      map_mul' := fun _ _ ↦ MultiplicativeLattice.OfFrame.ext (TopologicalSpace.Opens.ext rfl) }
  let y : MultiplicativeLattice.OfFrame (TopologicalSpace.Opens (Fin 4)) :=
    ⟨⟨{0, 1, 3}, fun h2 ↦ by simp at h2⟩⟩
  have hφ_inj : Function.Injective φ := fun u v huv ↦ MultiplicativeLattice.OfFrame.ext (Set.ext
    fun j ↦ by
      have hset : collapseFin4To3 ⁻¹' u.of = collapseFin4To3 ⁻¹' v.of :=
        congrArg (fun z ↦ (z.of : Set (Fin 4))) huv
      fin_cases j
      · simpa [collapseFin4To3] using congrArg ((0 : Fin 4) ∈ ·) hset
      · simpa [collapseFin4To3] using congrArg ((1 : Fin 4) ∈ ·) hset
      · simpa [collapseFin4To3] using congrArg ((2 : Fin 4) ∈ ·) hset)
  have hy_ess : IsEssentialElement y := by
    rw [isEssentialElement_iff]; intro z hz hbot
    obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      hz (MultiplicativeLattice.OfFrame.ext (TopologicalSpace.Opens.ext hempty))
    have hmem : ∃ k : Fin 4, k ∈ ({0, 1, 3} : Set (Fin 4)) ∧ k ∈ (z.of : Set (Fin 4)) := by
      fin_cases i
      · exact ⟨0, by simp, hi⟩
      · exact ⟨1, by simp, hi⟩
      · exact ⟨3, by simp, z.of.isOpen hi⟩
      · exact ⟨3, by simp, hi⟩
    obtain ⟨k, hky, hkz⟩ := hmem
    exact (hbot ▸ ⟨hky, hkz⟩ : k ∈ ((⊥ : MultiplicativeLattice.OfFrame
      (TopologicalSpace.Opens (Fin 4))).of : Set (Fin 4)))
  have hcontr : (φ.contraction y).of = ({0, 1} : Set (Fin 3)) := by
    refine Set.Subset.antisymm (fun j hj ↦ ?_) (φ.le_contraction_iff.mpr ?_)
    · have hle : collapseFin4To3 ⁻¹' (φ.contraction y).of ⊆ ({0, 1, 3} : Set (Fin 4)) :=
        φ.apply_contraction_le y
      fin_cases j
      · simp
      · simp
      · exact False.elim (by
          have h2 := hle (show (2 : Fin 4) ∈ collapseFin4To3 ⁻¹' (φ.contraction y).of from hj)
          simp at h2)
    · change collapseFin4To3 ⁻¹' ({0, 1} : Set (Fin 3)) ⊆ ({0, 1, 3} : Set (Fin 4))
      intro i hi; fin_cases i <;> simp [collapseFin4To3] at hi ⊢
  refine ⟨φ, y, hφ_inj, fun _ _ ↦ rfl, hy_ess, hy_ess.isMuElement, ?_⟩
  rw [isMuElement_ofFrame_iff, hcontr]; exact not_isMuElement_pair_zero_one_fin3

/-! ### Regularity in Frames and Preservation by $\kappa_a(x) = x \vee a$ -/

private lemma isEssentialElement_sup_compl {L : Type*} [HeytingAlgebra L] (b : L) :
    IsEssentialElement (b ⊔ bᶜ) := by
  rw [isEssentialElement_iff_eq_bot]; intro y hbot
  rw [inf_sup_right, sup_eq_bot_iff] at hbot
  exact (inf_eq_right.mpr (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hbot.1))).symm.trans
    hbot.2

/-- In a frame $L$, $\kappa_a(x) = x \vee a$ preserves essential elements iff $a$ is regular. -/
theorem kappaUp_preserves_essential_iff_isRegular {L : Type*} [Order.Frame L]
    (a : L) : (∀ x : L, IsEssentialElement x → IsEssentialElement (kappaUp a x)) ↔
      Heyting.IsRegular a := by
  change _ ↔ aᶜᶜ = a
  constructor
  · intro h
    have hess := isEssentialElement_iff_eq_bot.mp (h (a ⊔ aᶜ) (isEssentialElement_sup_compl a))
    have hmeet : kappaUp a (a ⊔ aᶜ) ⊓ ⟨aᶜᶜ, le_compl_compl⟩ = ⊥ := by
      apply Subtype.ext; rw [Set.Ici.coe_inf, coe_kappaUp, Set.Ici.coe_bot]
      change ((a ⊔ aᶜ) ⊔ a) ⊓ aᶜᶜ = a
      rw [show (a ⊔ aᶜ) ⊔ a = a ⊔ aᶜ by ac_rfl, inf_sup_right, inf_eq_left.mpr le_compl_compl,
        inf_compl_eq_bot, sup_bot_eq]
    exact congrArg Subtype.val (hess ⟨aᶜᶜ, le_compl_compl⟩ hmeet)
  · intro ha x hx
    rw [isEssentialElement_iff_eq_bot] at hx ⊢
    intro y hy; apply Subtype.ext; rw [Set.Ici.coe_bot]; refine le_antisymm ?_ y.2
    suffices hle : y.1 ≤ aᶜᶜ from hle.trans ha.le
    rw [le_compl_iff_disjoint_left, disjoint_iff]; apply hx
    have hval : (x ⊔ a) ⊓ y.1 = a := by
      simpa [Set.Ici.coe_inf, coe_kappaUp, Set.Ici.coe_bot] using congrArg Subtype.val hy
    have hxy_le : x ⊓ y.1 ≤ a := (inf_le_inf_right y.1 le_sup_left).trans hval.le
    rw [show x ⊓ (aᶜ ⊓ y.1) = aᶜ ⊓ (x ⊓ y.1) by ac_rfl]
    exact eq_bot_iff.mpr ((inf_le_inf_left aᶜ hxy_le).trans compl_inf_eq_bot.le)

/-- If $a$ is regular in a frame $L$, then $\kappa_a(x) = x \vee a$ preserves $\mu$-elements. -/
theorem isMuElement_kappaUp_of_isRegular {L : Type*} [Order.Frame L] {a x : L}
    (ha : Heyting.IsRegular a) (hx : IsMuElement x) : IsMuElement (kappaUp a x) := by
  have ha' : aᶜᶜ = a := ha.eq
  have hnot_le_iff {u : L} : ¬ u ≤ a ↔ aᶜ ⊓ u ≠ ⊥ :=
    not_congr (Iff.trans ⟨fun h ↦ h.trans ha'.symm.le, fun h ↦ h.trans ha'.le⟩
      (le_compl_iff_disjoint_left.trans disjoint_iff))
  have hsup_inf_ne {v : L} (hav : a ≤ v) : (x ⊔ a) ⊓ v ≠ a ↔ ¬ x ⊓ v ≤ a := by
    rw [inf_sup_right, inf_eq_left.mpr hav, Ne, sup_eq_right]
  have hup : IsMuElementUp (x ⊔ a) a := by
    rw [isMuElementUp_iff_forall_two]
    refine ⟨le_sup_right, fun y z hay haz hyz hxy hxz ↦ ?_⟩
    have hayz : a ≤ y ⊓ z := le_inf hay haz
    have hc_yz : aᶜ ⊓ (y ⊓ z) ≠ ⊥ := hnot_le_iff.mp fun hle ↦ hyz (le_antisymm hle hayz)
    have hc_xy : aᶜ ⊓ (x ⊓ y) ≠ ⊥ := hnot_le_iff.mp ((hsup_inf_ne hay).mp hxy)
    have hc_xz : aᶜ ⊓ (x ⊓ z) ≠ ⊥ := hnot_le_iff.mp ((hsup_inf_ne haz).mp hxz)
    have hmeet : (aᶜ ⊓ y) ⊓ (aᶜ ⊓ z) = aᶜ ⊓ (y ⊓ z) := by ac_rfl
    have hx₁ : x ⊓ (aᶜ ⊓ y) ≠ ⊥ := (show x ⊓ (aᶜ ⊓ y) = aᶜ ⊓ (x ⊓ y) by ac_rfl).symm ▸ hc_xy
    have hx₂ : x ⊓ (aᶜ ⊓ z) ≠ ⊥ := (show x ⊓ (aᶜ ⊓ z) = aᶜ ⊓ (x ⊓ z) by ac_rfl).symm ▸ hc_xz
    have hres := isMuElement_iff_forall_two.mp hx (aᶜ ⊓ y) (aᶜ ⊓ z) (hmeet.symm ▸ hc_yz) hx₁ hx₂
    have hres' : aᶜ ⊓ (x ⊓ (y ⊓ z)) ≠ ⊥ :=
      (show x ⊓ ((aᶜ ⊓ y) ⊓ (aᶜ ⊓ z)) = aᶜ ⊓ (x ⊓ (y ⊓ z)) by ac_rfl) ▸ hres
    exact (hsup_inf_ne hayz).mpr (hnot_le_iff.mpr hres')
  rw [isMuElementUp_def] at hup; rcases hup with ⟨_, hmu⟩; simpa [kappaUp_def] using hmu

/-- An element $a$ of a frame $L$ is regular iff $\kappa_a$ preserves both essential elements and
$\mu$-elements. -/
theorem isRegular_iff_kappaUp_preserves_essential_and_mu {L : Type*} [Order.Frame L]
    (a : L) : Heyting.IsRegular a ↔
      (∀ x : L, IsEssentialElement x → IsEssentialElement (kappaUp a x)) ∧
        (∀ x : L, IsMuElement x → IsMuElement (kappaUp a x)) :=
  ⟨fun ha ↦ ⟨(kappaUp_preserves_essential_iff_isRegular a).mpr ha,
    fun _ hx ↦ isMuElement_kappaUp_of_isRegular ha hx⟩,
   fun h ↦ (kappaUp_preserves_essential_iff_isRegular a).mp h.1⟩

/-- Three-way equivalence (`List.TFAE`) characterizing frame regularity of $a$ via $\kappa_a$. -/
theorem kappaUp_tfae {L : Type*} [Order.Frame L] (a : L) :
    List.TFAE
      [∀ x : L, IsEssentialElement x → IsEssentialElement (kappaUp a x),
       Heyting.IsRegular a,
       (∀ x : L, IsEssentialElement x → IsEssentialElement (kappaUp a x)) ∧
         (∀ x : L, IsMuElement x → IsMuElement (kappaUp a x))] := by
  tfae_have 1 ↔ 2 := kappaUp_preserves_essential_iff_isRegular a
  tfae_have 2 ↔ 3 := isRegular_iff_kappaUp_preserves_essential_and_mu a
  tfae_finish

/-! ### Transitivity, Downset Meets, and Pseudo-Complement Extensions -/

/-- Transitivity from downset $\mu$-elements to ambient $\mu$-elements: if $n \leadsto_\mu
n'^\downarrow$ and $n'$ is a $\mu$-element of $L$, then $n$ is a $\mu$-element of $L$. -/
theorem IsMuElementDown.isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L] {n n' : L}
    (hnn' : IsMuElementDown n n') (hn' : IsMuElement n') : IsMuElement n := by
  rcases isMuElementDown_iff_forall_two.mp hnn' with ⟨hle, hdown⟩
  rw [isMuElement_iff_forall_two] at hn' ⊢
  intro k₁ k₂ hk₁₂ hnk₁ hnk₂
  have hn'₁ : n' ⊓ k₁ ≠ ⊥ :=
    fun h ↦ hnk₁ (eq_bot_iff.mpr ((inf_le_inf_right k₁ hle).trans h.le))
  have hn'₂ : n' ⊓ k₂ ≠ ⊥ :=
    fun h ↦ hnk₂ (eq_bot_iff.mpr ((inf_le_inf_right k₂ hle).trans h.le))
  have hmeet : (n' ⊓ k₁) ⊓ (n' ⊓ k₂) = n' ⊓ (k₁ ⊓ k₂) := by ac_rfl
  have hres := hdown (n' ⊓ k₁) (n' ⊓ k₂) inf_le_left inf_le_left
    (hmeet.symm ▸ hn' k₁ k₂ hk₁₂ hn'₁ hn'₂)
    (by rwa [← inf_assoc, inf_eq_left.mpr hle]) (by rwa [← inf_assoc, inf_eq_left.mpr hle])
  rwa [hmeet, ← inf_assoc, inf_eq_left.mpr hle] at hres

private lemma IsMuElementDown.inf_of_le {L : Type*} [SemilatticeInf L] [OrderBot L] {a b c : L}
    (h : IsMuElementDown a c) (hbc : b ≤ c) : IsMuElementDown (a ⊓ b) b := by
  rw [isMuElementDown_def] at h; rcases h with ⟨_, ha_mu⟩
  have hdown := isMuElementDown_iff_forall_two.mp (ha_mu.isMuElementDown_inf ⟨b, hbc⟩)
  exact isMuElementDown_iff_forall_two.mpr ⟨inf_le_right, fun y z hyb hzb hyz hay haz hbot ↦
    hdown.2 ⟨y, hyb.trans hbc⟩ ⟨z, hzb.trans hbc⟩ hyb hzb
      (fun h ↦ hyz (congrArg Subtype.val h)) (fun h ↦ hay (congrArg Subtype.val h))
      (fun h ↦ haz (congrArg Subtype.val h)) (Subtype.ext hbot)⟩

/-- Compatibility of downset $\mu$-elements with binary meets: if $a_1 \leadsto_\mu b_1^\downarrow$
and $a_2 \leadsto_\mu b_2^\downarrow$, then $(a_1 \wedge a_2) \leadsto_\mu
(b_1 \wedge b_2)^\downarrow$. -/
theorem IsMuElementDown.inf {L : Type*} [SemilatticeInf L] [OrderBot L] {a₁ a₂ b₁ b₂ : L}
    (h₁ : IsMuElementDown a₁ b₁) (h₂ : IsMuElementDown a₂ b₂) :
    IsMuElementDown (a₁ ⊓ a₂) (b₁ ⊓ b₂) := by
  let b := b₁ ⊓ b₂
  have h₁' := h₁.inf_of_le (inf_le_left : b ≤ b₁)
  have h₂' := h₂.inf_of_le (inf_le_right : b ≤ b₂)
  rw [isMuElementDown_def] at h₁' h₂' ⊢
  rcases h₁' with ⟨_, hb₁⟩; rcases h₂' with ⟨_, hb₂⟩
  have hab_le : a₁ ⊓ a₂ ≤ b := inf_le_inf (isMuElementDown_iff_forall_two.mp h₁).1
    (isMuElementDown_iff_forall_two.mp h₂).1
  refine ⟨hab_le, ?_⟩
  have hmeet_eq :
      (⟨a₁ ⊓ b, inf_le_right⟩ : Set.Iic b) ⊓ ⟨a₂ ⊓ b, inf_le_right⟩ = ⟨a₁ ⊓ a₂, hab_le⟩ := by
    apply Subtype.ext; change (a₁ ⊓ b) ⊓ (a₂ ⊓ b) = a₁ ⊓ a₂
    rw [show (a₁ ⊓ b) ⊓ (a₂ ⊓ b) = (a₁ ⊓ a₂) ⊓ b by ac_rfl, inf_eq_left.mpr hab_le]
  exact hmeet_eq ▸ hb₁.inf hb₂

/-- In a frame $L$, if $b$ is a pseudo-complement of $a$ and $c$ is a $\mu$-element of $L$, then
$(b \vee c) \leadsto_\mu b^\uparrow$. -/
theorem IsPseudocomplement.isMuElementUp_sup {L : Type*} [Order.Frame L] {a b c : L}
    (hb : IsPseudocomplement a b) (hc : IsMuElement c) : IsMuElementUp (b ⊔ c) b := by
  have hb_reg : Heyting.IsRegular b := by
    rw [isPseudocomplement_iff_eq_compl.mp hb]
    exact Heyting.isRegular_compl a
  rw [isMuElementUp_def]; refine ⟨le_sup_left, ?_⟩
  have heq : (⟨b ⊔ c, le_sup_left⟩ : Set.Ici b) = kappaUp b c := by
    apply Subtype.ext; rw [coe_kappaUp]; exact sup_comm b c
  exact heq ▸ isMuElement_kappaUp_of_isRegular hb_reg hc

/-- Failure of the upset analogue of join compatibility in `Set (Fin 5)`. -/
theorem isMuElementUp_not_isMuElementUp_sup_fin5 :
    IsMuElementUp ({0, 1} : Set (Fin 5)) {0} ∧ IsMuElementUp ({2, 3} : Set (Fin 5)) {2} ∧
      ¬ IsMuElementUp (({0, 1} : Set (Fin 5)) ⊔ {2, 3}) ({0} ⊔ {2}) ∧
      ¬ IsMuElement (({0, 1} : Set (Fin 5)) ⊔ {2, 3}) := by
  refine ⟨isMuElementUp_pair_singleton (by decide), isMuElementUp_pair_singleton (by decide),
    ?_, ?_⟩
  · rw [isMuElementUp_iff_forall_two]; push Not; intro _
    refine ⟨{0, 1, 2, 4}, {0, 2, 3, 4},
      fun i hi ↦ by rcases hi with rfl | rfl <;> simp,
      fun i hi ↦ by rcases hi with rfl | rfl <;> simp, ?_, ?_, ?_, by ext i; fin_cases i <;> simp⟩
    · intro h
      have h4 : (4 : Fin 5) ∈ (({0} : Set (Fin 5)) ⊔ {2}) := h ▸ by simp
      rcases h4 with h4 | h4 <;> simp at h4
    · intro h
      have h1 : (1 : Fin 5) ∈ (({0} : Set (Fin 5)) ⊔ {2}) := h ▸ ⟨Or.inl (by simp), by simp⟩
      rcases h1 with h1 | h1 <;> simp at h1
    · intro h
      have h3 : (3 : Fin 5) ∈ (({0} : Set (Fin 5)) ⊔ {2}) := h ▸ ⟨Or.inr (by simp), by simp⟩
      rcases h3 with h3 | h3 <;> simp at h3
  · rw [isMuElement_iff_forall_two]; push Not
    exact ⟨{0, 4}, {1, 4}, Set.nonempty_iff_ne_empty.mp ⟨4, by simp⟩,
      Set.nonempty_iff_ne_empty.mp ⟨0, Or.inl (by simp), by simp⟩,
      Set.nonempty_iff_ne_empty.mp ⟨1, Or.inl (by simp), by simp⟩, by ext i; fin_cases i <;> simp⟩

/-! ### Maximal Elements Disjoint from Pseudo-Complements -/

/-- In an upper continuous complete lattice, if $a \wedge b = \bot$, there exists a maximal element
$c$ satisfying $a \le c$ and $b \wedge c = \bot$. -/
theorem exists_maximal_le_and_inf_eq_bot {L : Type*} [CompleteLattice L]
    [IsUpperContinuousLattice L] {a b : L} (hab : a ⊓ b = ⊥) :
    ∃ c : L, Maximal (fun z : L ↦ a ≤ z ∧ b ⊓ z = ⊥) c := by
  obtain ⟨c, _, hc⟩ := zorn_le_nonempty₀ {z : L | a ≤ z ∧ b ⊓ z = ⊥} (fun C hC hchain y hyC ↦
    ⟨sSup C, ⟨le_trans (hC hyC).1 (le_sSup hyC),
      disjoint_sSup_of_directedOn ⟨y, hyC⟩ hchain.directedOn fun z hz ↦ (hC hz).2⟩,
      fun z hz ↦ le_sSup hz⟩) a ⟨le_rfl, inf_comm a b ▸ hab⟩
  exact ⟨c, hc⟩

/-- If $b$ is a pseudo-complement of $a$ and $a \le c$ with $b \wedge c = \bot$, then $a$ is
essential in $c^\downarrow$. -/
theorem IsPseudocomplement.isEssentialDown_of_le_of_inf_eq_bot {L : Type*} [SemilatticeInf L]
    [OrderBot L] {a b c : L} (hb : IsPseudocomplement a b) (hac : a ≤ c) (hbc : b ⊓ c = ⊥) :
    IsEssentialDown a c :=
  isEssentialDown_iff.mpr ⟨hac, fun _ hxc hx0 hax ↦
    hx0 (eq_bot_iff.mpr ((le_inf (hb.le_of_inf_eq_bot hax) hxc).trans hbc.le))⟩

/-- In a frame $L$, if $b$ is a pseudo-complement of $a$ and $c$ is maximal with respect to
$a \le c$ and $b \wedge c = \bot$, then $a \leadsto_\mu c^\downarrow$. -/
theorem IsPseudocomplement.isMuElementDown_of_maximal {L : Type*} [Order.Frame L] {a b c : L}
    (hb : IsPseudocomplement a b) (hc : Maximal (fun z : L ↦ a ≤ z ∧ b ⊓ z = ⊥) c) :
    IsMuElementDown a c :=
  (hb.isEssentialDown_of_le_of_inf_eq_bot hc.prop.1 hc.prop.2).isMuElementDown

/-- Witness in `Set (Fin 3)` that $c$ in the pseudo-complement construction need not be maximal
with respect to $a \leadsto_\mu c^\downarrow$. -/
theorem maximal_disjoint_not_maximal_isMuElementDown_fin3 :
    IsPseudocomplement ({0} : Set (Fin 3)) {1, 2} ∧
      Maximal (fun z : Set (Fin 3) ↦ {0} ≤ z ∧ ({1, 2} : Set (Fin 3)) ⊓ z = ⊥) {0} ∧
      IsMuElementDown ({0} : Set (Fin 3)) {0, 1} ∧
      ({0} : Set (Fin 3)) < {0, 1} ∧ ({0, 1} : Set (Fin 3)) ⊓ {1, 2} ≠ ⊥ := by
  refine ⟨isPseudocomplement_iff_eq_compl.mpr (by ext i; fin_cases i <;> decide), ?_, ?_, ?_,
    Set.nonempty_iff_ne_empty.mp ⟨1, by simp, by simp⟩⟩
  · refine ⟨⟨le_rfl, by ext i; fin_cases i <;> simp⟩, fun z hz _ i hi ↦ ?_⟩
    fin_cases i
    · simp
    · exact False.elim ((hz.2 ▸ ⟨by simp, hi⟩ : (1 : Fin 3) ∈ (⊥ : Set (Fin 3))))
    · exact False.elim ((hz.2 ▸ ⟨by simp, hi⟩ : (2 : Fin 3) ∈ (⊥ : Set (Fin 3))))
  · have hdown := (isMuElement_singleton (0 : Fin 3)).isMuElementDown_inf ({0, 1} : Set (Fin 3))
    rwa [show ({0} : Set (Fin 3)) ⊓ {0, 1} = {0} by ext i; fin_cases i <;> simp] at hdown
  · refine lt_of_le_of_ne (fun i hi ↦ Or.inl (Set.mem_singleton_iff.mp hi)) fun h ↦ ?_
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ by simp
    simp at h1

/-! ### Socle Identities and Bounds in Modular Compactly Generated Lattices -/

private lemma exists_disjoint_and_isEssentialElement_sup {L : Type*} [CompleteLattice L]
    [IsModularLattice L] [IsUpperContinuousLattice L] (b : L) :
    ∃ y : L, b ⊓ y = ⊥ ∧ IsEssentialElement (b ⊔ y) := by
  obtain ⟨y, _, hy⟩ := zorn_le_nonempty₀ {z : L | b ⊓ z = ⊥} (fun C hC hchain z hzC ↦
    ⟨sSup C, disjoint_sSup_of_directedOn ⟨z, hzC⟩ hchain.directedOn hC, fun w hw ↦ le_sSup hw⟩)
    ⊥ (inf_bot_eq b)
  refine ⟨y, hy.prop, isEssentialElement_iff_eq_bot.mpr fun w hw ↦ ?_⟩
  have hdisj_sup : b ⊓ (y ⊔ w) = ⊥ := disjoint_iff.mp
    ((disjoint_iff.mpr hy.prop).disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.mpr hw))
  have hw_le : w ≤ b ⊔ y := le_sup_right.trans ((hy.le_of_ge hdisj_sup le_sup_left).trans
    le_sup_right)
  exact (inf_eq_right.mpr hw_le).symm.trans hw

/-- In a modular compactly generated complete lattice, the infimum of all essential elements
coincides with the socle $\mathrm{Soc}(L)$ (Călugăreanu). -/
theorem sInf_isEssentialElement_eq_socle {L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsCompactlyGenerated L] : sInf {x : L | IsEssentialElement x} = socle L := by
  let e := sInf {x : L | IsEssentialElement x}
  apply le_antisymm
  · have hcompl : ComplementedLattice (Set.Iic e) := by
      rw [Set.Iic.complementedLattice_iff]; intro b hbe
      obtain ⟨y, hby, hess⟩ := exists_disjoint_and_isEssentialElement_sup b
      refine ⟨e ⊓ y, inf_le_left,
        eq_bot_iff.mpr ((inf_le_inf_left b inf_le_right).trans hby.le), ?_⟩
      rw [inf_comm e y, ← sup_inf_assoc_of_le y hbe, inf_comm (b ⊔ y) e,
        inf_eq_left.mpr (sInf_le hess)]
    have _ : IsAtomistic (Set.Iic e) := complementedLattice_iff_isAtomistic.mp hcompl
    obtain ⟨u, hu, hu_atoms⟩ := eq_sSup_atoms (⊤ : Set.Iic e)
    have he_eq : e = sSup (((↑) : Set.Iic e → L) '' u) := by
      simpa [Set.Iic.coe_sSup] using congrArg Subtype.val hu
    rw [show sInf {x : L | IsEssentialElement x} = e from rfl, he_eq, sSup_le_iff]
    rintro _ ⟨a, hau, rfl⟩
    exact IsAtom.le_socle (IsAtom.of_isAtom_coe_Iic (hu_atoms a hau))
  · rw [socle_def, sSup_le_iff]
    exact fun a ha ↦ le_sInf fun x hx ↦ inf_eq_right.mp
      ((ha.le_iff.mp inf_le_right).resolve_left (isEssentialElement_iff.mp hx a ha.1))

/-- The infimum of all $\mu$-elements of a complete lattice lies below the socle. -/
theorem sInf_isMuElement_le_socle {L : Type*} [CompleteLattice L] :
    sInf {x : L | IsMuElement x} ≤ socle L := (sInf_le isMuElement_bot).trans bot_le

/-- Non-vacuous strengthening excluding $\bot$: in a nontrivial modular compactly generated
complete lattice, the infimum of all nonzero $\mu$-elements lies below the socle. -/
theorem sInf_ne_bot_isMuElement_le_socle {L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsCompactlyGenerated L] [Nontrivial L] :
    sInf {x : L | x ≠ ⊥ ∧ IsMuElement x} ≤ socle L := by
  rw [← sInf_isEssentialElement_eq_socle]
  exact sInf_le_sInf fun _ hx ↦ ⟨hx.ne_bot, hx.isMuElement⟩

/-- If a complete lattice has no proper $\mu$-elements (including $\bot$), then its socle equals
$\top$. -/
theorem socle_eq_top_of_forall_isProper_not_isMuElement {L : Type*} [CompleteLattice L]
    (h : ∀ x : L, MultiplicativeLattice.IsProper x → ¬ IsMuElement x) : socle L = ⊤ := by
  have hbot_top : (⊥ : L) = ⊤ := by
    by_contra hne
    exact h ⊥ (MultiplicativeLattice.isProper_iff.mpr (lt_top_iff_ne_top.mpr hne)) isMuElement_bot
  exact top_unique (hbot_top ▸ bot_le)

/-- Non-vacuous strengthening in a modular compactly generated complete lattice: if $L$ has no
nonzero proper $\mu$-elements, then $L$ is complemented and $\mathrm{Soc}(L) = \top$. -/
theorem socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement {L : Type*} [CompleteLattice L]
    [IsModularLattice L] [IsCompactlyGenerated L]
    (h : ∀ x : L, x ≠ ⊥ → MultiplicativeLattice.IsProper x → ¬ IsMuElement x) : socle L = ⊤ := by
  have hcompl : ComplementedLattice L := by
    rw [complementedLattice_iff]; intro b
    obtain ⟨y, hby, hess⟩ := exists_disjoint_and_isEssentialElement_sup b
    refine ⟨y, disjoint_iff.mpr hby, codisjoint_iff.mpr ?_⟩
    by_contra hne_top
    have hprop := MultiplicativeLattice.isProper_iff.mpr (lt_top_iff_ne_top.mpr hne_top)
    by_cases hne_bot : b ⊔ y = ⊥
    · exact hne_top (hne_bot.trans
        (isEssentialElement_iff_eq_bot.mp hess ⊤ (by rw [hne_bot, bot_inf_eq])).symm)
    · exact h (b ⊔ y) hne_bot hprop hess.isMuElement
  have _ : IsAtomistic L := complementedLattice_iff_isAtomistic.mp hcompl
  rw [socle_def]; exact sSup_atoms_eq_top

end Papers.arxiv_2503_06739
