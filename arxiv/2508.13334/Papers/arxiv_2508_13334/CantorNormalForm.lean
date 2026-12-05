module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "A higher arithmetic on
   the ordinals", arXiv:2508.13334, https://arxiv.org/abs/2508.13334v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.ToNat
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Principal

/-!
# Cantor Normal Form and Additive Principal Preliminaries

This file formalizes the Section 4 preliminaries on additive principal ordinals, Cantor Normal Form
(CNF), uniqueness of CNF, basic examples, length characterizations, and the head/tail
decomposition of an ordinal from Adrian Ducourtial's *"A higher arithmetic on the ordinals"*
(`arXiv:2508.13334`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_13334.IsAdditivePrincipal`: positive ordinals closed under addition.
- `Papers.arxiv_2508_13334.isAdditivePrincipal_iff_exists_omega0_opow`: characterization of
  additive principal ordinals as powers `ω ^ α`.
- `Papers.arxiv_2508_13334.omega0_opow_add_omega0_opow_eq_right_iff`: absorption law
  `ω ^ α + ω ^ β = ω ^ β ↔ α < β`.
- `Papers.arxiv_2508_13334.IsCNF`, `Papers.arxiv_2508_13334.cnfExps`,
  `Papers.arxiv_2508_13334.existsUnique_isCNF`: Cantor Normal Form predicate, canonical exponent
  list, and existence/uniqueness of CNF.
- `Papers.arxiv_2508_13334.cnfExps_length_eq_zero_iff`,
  `Papers.arxiv_2508_13334.cnfExps_length_eq_one_iff`,
  `Papers.arxiv_2508_13334.two_le_length_cnfExps_iff`: length characterizations of `cnfExps`.
- `Papers.arxiv_2508_13334.cnfHead`, `Papers.arxiv_2508_13334.cnfTail`: head and tail of an
  ordinal in CNF, together with descent, successor, limit, finite, and splitting identities.

## Source correspondence

Formalizes `main.tex` (`arXiv:2508.13334v3`), Section 4
(lines 163–212):

- Additive principal ordinals definition (lines 163–165): `IsAdditivePrincipal`,
  `isAdditivePrincipal_iff`.
- Additive principal characterization theorem (lines 169–171):
  `isAdditivePrincipal_iff_exists_omega0_opow`.
- Absorption of powers of `ω` (line 177): `omega0_opow_add_omega0_opow_eq_right_iff`.
- Cantor Normal Form definition (`\label{cnf}`, lines 179–185): `IsCNF`.
- Existence and uniqueness of CNF (lines 189–191): `cnfExps`, `isCNF_cnfExps`,
  `eq_cnfExps_of_isCNF`, `existsUnique_isCNF`.
- CNF examples and term-count splitting (lines 197–199): `cnfExps_zero`, `cnfExps_omega0_opow`,
  `cnfExps_natCast`, `cnfExps_one`, `cnfExps_length_eq_zero_iff`, `cnfExps_length_eq_one_iff`,
  `two_le_length_cnfExps_iff`.
- Head and tail decomposition (lines 207–212): `cnfHead`, `cnfTail`, `cnfHead_add_cnfTail`,
  `cnfHead_eq_omega0_opow_head`, `cnfTail_eq_sum_tail`, `cnfHead_lt_self`, `cnfTail_lt_self`,
  `cnfTail_pos`, `one_le_cnfHead`, `cnfHead_add_one`, `cnfTail_add_one`,
  `cnfHead_natCast_add_one`, `cnfTail_natCast_add_one`, `isSuccLimit_cnfTail_of_isSuccLimit`,
  `one_lt_cnfHead_of_isSuccLimit`, `cnfHead_cnfHead_add`, `cnfTail_cnfHead_add`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_13334

open Ordinal
open scoped Ordinal

universe u

/-! ### Additive principal ordinals -/

/-- An ordinal `γ` is additive principal if `0 < γ` and `γ` is closed under ordinal addition on
elements strictly below `γ`. -/
def IsAdditivePrincipal (γ : Ordinal.{u}) : Prop :=
  0 < γ ∧ Ordinal.IsPrincipal (· + ·) γ

/-- Unfolding characterization of `IsAdditivePrincipal`. -/
theorem isAdditivePrincipal_iff {γ : Ordinal.{u}} :
    IsAdditivePrincipal γ ↔ 0 < γ ∧ Ordinal.IsPrincipal (· + ·) γ :=
  Iff.rfl

/-- Elementwise formulation of `IsAdditivePrincipal`. -/
theorem isAdditivePrincipal_iff_forall {γ : Ordinal.{u}} :
    IsAdditivePrincipal γ ↔ 0 < γ ∧ ∀ ⦃α β : Ordinal.{u}⦄, α < γ → β < γ → α + β < γ :=
  Iff.rfl

/-- Every ordinal power `ω ^ α` is additive principal. -/
theorem isAdditivePrincipal_omega0_opow (α : Ordinal.{u}) : IsAdditivePrincipal (ω ^ α) :=
  ⟨opow_pos α omega0_pos, isPrincipal_add_omega0_opow α⟩

/-- A positive ordinal is additive principal if and only if it equals `ω ^ α` for some ordinal
`α`. -/
theorem isAdditivePrincipal_iff_exists_omega0_opow {β : Ordinal.{u}} :
    IsAdditivePrincipal β ↔ ∃ α : Ordinal.{u}, β = ω ^ α := by
  refine ⟨fun ⟨hpos, hp⟩ ↦ ?_, ?_⟩
  · rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with (rfl | ⟨α, rfl⟩)
    · exact (lt_irrefl 0 hpos).elim
    · exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    exact isAdditivePrincipal_omega0_opow α

/-- Left absorption for powers of `ω`: `ω ^ α + ω ^ β = ω ^ β` if and only if `α < β`. -/
theorem omega0_opow_add_omega0_opow_eq_right_iff {α β : Ordinal.{u}} :
    ω ^ α + ω ^ β = ω ^ β ↔ α < β := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : ω ^ α < ω ^ α + ω ^ β := lt_add_of_pos_right (ω ^ α) (opow_pos β omega0_pos)
    rw [h] at hlt
    exact (opow_lt_opow_iff_right one_lt_omega0).1 hlt
  · exact add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).2 h)

/-! ### Cantor Normal Form -/

/-- A list of exponents `exps` is a Cantor Normal Form (CNF) of `β` when `exps` is weakly
decreasing and the sum `∑ e ∈ exps, ω ^ e` equals `β`. -/
def IsCNF (β : Ordinal.{u}) (exps : List Ordinal.{u}) : Prop :=
  exps.SortedGE ∧ (exps.map (ω ^ ·)).sum = β

/-- Unfolding characterization of `IsCNF`. -/
theorem isCNF_iff {β : Ordinal.{u}} {exps : List Ordinal.{u}} :
    IsCNF β exps ↔ exps.SortedGE ∧ (exps.map (ω ^ ·)).sum = β :=
  Iff.rfl

/-- The canonical CNF exponent list of an ordinal `β`, obtained by expanding each `(e, c)` pair of
`Ordinal.CNF ω β` into `c` copies of `e`. -/
noncomputable def cnfExps (β : Ordinal.{u}) : List Ordinal.{u} :=
  (Ordinal.CNF ω β).flatMap fun p ↦ List.replicate p.2.card.toNat p.1

/-- Unfolding identity for `cnfExps`. -/
theorem cnfExps_def (β : Ordinal.{u}) :
    cnfExps β = (Ordinal.CNF ω β).flatMap fun p ↦ List.replicate p.2.card.toNat p.1 := by
  rw [cnfExps]

private theorem sortedGE_replicate (n : ℕ) (a : Ordinal.{u}) :
    (List.replicate n a).SortedGE := by
  simp [List.sortedGE_iff_pairwise, List.pairwise_replicate]

private theorem sortedGE_flatMap_replicate {l : List (Ordinal.{u} × Ordinal.{u})}
    (hl : (l.map Prod.fst).SortedGE) (f : Ordinal.{u} × Ordinal.{u} → ℕ) :
    (l.flatMap fun p ↦ List.replicate (f p) p.1).SortedGE := by
  induction l with
  | nil => exact List.sortedGE_nil
  | cons p t ih =>
    rw [List.map_cons, List.sortedGE_cons] at hl
    rw [List.flatMap_cons, List.sortedGE_append]
    refine ⟨sortedGE_replicate (f p) p.1, ih hl.2, fun a ha b hb ↦ ?_⟩
    rw [List.mem_replicate] at ha
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨q, hq, hbq⟩
    rw [List.mem_replicate] at hbq
    rw [ha.2, hbq.2]
    exact hl.1 q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)

private theorem sum_map_omega0_opow_flatMap_replicate
    {l : List (Ordinal.{u} × Ordinal.{u})} (hl : ∀ p ∈ l, p.2 < ω) :
    ((l.flatMap fun p ↦ List.replicate p.2.card.toNat p.1).map (ω ^ ·)).sum =
      l.foldr (fun p r ↦ ω ^ p.1 * p.2 + r) 0 := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp : p.2 < ω := hl p List.mem_cons_self
    obtain ⟨n, hn⟩ := lt_omega0.1 hp
    have hcard : p.2.card.toNat = n := by
      rw [hn, card_nat, Cardinal.toNat_natCast]
    have ht : ∀ q ∈ t, q.2 < ω := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, hcard, ← hn, ih ht, List.foldr_cons]

private theorem sum_map_omega0_opow_lt {e : Ordinal.{u}} {l : List Ordinal.{u}}
    (hl : ∀ x ∈ l, x < e) : (l.map (ω ^ ·)).sum < ω ^ e := by
  induction l with
  | nil => simpa using opow_pos e omega0_pos
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons]
    refine isPrincipal_add_omega0_opow e ?_ (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (hl x List.mem_cons_self)

private theorem sortedGE_cons_split (e : Ordinal.{u}) :
    ∀ l : List Ordinal.{u}, (e :: l).SortedGE →
      ∃ (k : ℕ) (r : List Ordinal.{u}), 0 < k ∧ (∀ x ∈ r, x < e) ∧ r.SortedGE ∧
        e :: l = List.replicate k e ++ r
  | [], _ => ⟨1, [], Nat.one_pos, fun _ h ↦ by simp at h, List.sortedGE_nil, by simp⟩
  | a :: t, h => by
    rw [List.sortedGE_cons] at h
    have hae : a ≤ e := h.1 a List.mem_cons_self
    obtain rfl | hne := eq_or_ne a e
    · obtain ⟨k, r, hk, hr, hrs, heq⟩ := sortedGE_cons_split a t h.2
      refine ⟨k + 1, r, Nat.succ_pos k, hr, hrs, ?_⟩
      rw [List.replicate_succ, List.cons_append, ← heq]
    · have halt : a < e := lt_of_le_of_ne hae hne
      refine ⟨1, a :: t, Nat.one_pos, fun x hx ↦ ?_, h.2, by simp⟩
      rcases List.mem_cons.1 hx with (rfl | hxt)
      · exact halt
      · exact lt_of_le_of_lt ((List.sortedGE_cons.1 h.2).1 x hxt) halt

private theorem le_sum_of_mem {a : Ordinal.{u}} : ∀ {l : List Ordinal.{u}}, a ∈ l → a ≤ l.sum
  | [], ha => by simp at ha
  | x :: t, ha => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 ha with (rfl | hxt)
    · exact le_self_add
    · exact (le_sum_of_mem hxt).trans le_add_self

/-- The canonical CNF exponent list `cnfExps β` is weakly decreasing. -/
theorem sortedGE_cnfExps (β : Ordinal.{u}) : (cnfExps β).SortedGE :=
  sortedGE_flatMap_replicate (Ordinal.CNF.sortedGT ω β).sortedGE _

/-- Summing `ω ^ e` over `cnfExps β` reconstructs `β`. -/
@[simp]
theorem sum_map_omega0_opow_cnfExps (β : Ordinal.{u}) : ((cnfExps β).map (ω ^ ·)).sum = β := by
  rw [cnfExps, sum_map_omega0_opow_flatMap_replicate]
  · exact Ordinal.CNF.foldr ω β
  · exact fun p hp ↦ Ordinal.CNF.snd_lt one_lt_omega0 hp

/-- `cnfExps β` is a Cantor Normal Form of `β`. -/
theorem isCNF_cnfExps (β : Ordinal.{u}) : IsCNF β (cnfExps β) :=
  ⟨sortedGE_cnfExps β, sum_map_omega0_opow_cnfExps β⟩

private theorem eq_cnfExps_of_isCNF_aux :
    ∀ (n : ℕ) {β : Ordinal.{u}} {exps : List Ordinal.{u}},
      exps.length = n → IsCNF β exps → exps = cnfExps β := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β exps hlen hcnf
    cases exps with
    | nil =>
      rcases hcnf with ⟨_, hsum⟩
      simp only [List.map_nil, List.sum_nil] at hsum
      subst hsum
      simp [cnfExps]
    | cons e t =>
      obtain ⟨k, r, hk, hr, hrs, heq⟩ := sortedGE_cons_split e t hcnf.1
      let y : Ordinal.{u} := (r.map (ω ^ ·)).sum
      have hy_lt : y < ω ^ e := sum_map_omega0_opow_lt hr
      have hβ : ω ^ e * (k : Ordinal.{u}) + y = β := by
        rw [← hcnf.2, heq, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul]
      have hcnf_list : Ordinal.CNF ω β = (e, (k : Ordinal.{u})) :: Ordinal.CNF ω y := by
        rw [← hβ]
        exact Ordinal.CNF.opow_mul_add one_lt_omega0 (Nat.cast_ne_zero.2 hk.ne')
          (natCast_lt_omega0 k) hy_lt
      have hrlen : r.length < n := by
        rw [← hlen, heq, List.length_append, List.length_replicate]
        omega
      have hr_eq : r = cnfExps y := ih r.length hrlen rfl ⟨hrs, rfl⟩
      rw [heq, hr_eq]
      conv_rhs => rw [cnfExps, hcnf_list, List.flatMap_cons, card_nat, Cardinal.toNat_natCast]
      rfl

/-- Uniqueness of Cantor Normal Form: any valid CNF exponent list of `β` equals `cnfExps β`. -/
theorem eq_cnfExps_of_isCNF {β : Ordinal.{u}} {exps : List Ordinal.{u}} (h : IsCNF β exps) :
    exps = cnfExps β :=
  eq_cnfExps_of_isCNF_aux exps.length rfl h

/-- Every ordinal has a unique Cantor Normal Form. -/
theorem existsUnique_isCNF (β : Ordinal.{u}) : ∃! exps : List Ordinal.{u}, IsCNF β exps :=
  ⟨cnfExps β, isCNF_cnfExps β, fun _ h ↦ eq_cnfExps_of_isCNF h⟩

/-- Every CNF exponent of an ordinal `ξ < ω ^ α` is strictly less than `α`. -/
theorem mem_cnfExps_lt_of_lt_omega0_opow {α ξ e : Ordinal.{u}} (hξ : ξ < ω ^ α)
    (he : e ∈ cnfExps ξ) : e < α := by
  have hle : ω ^ e ≤ ξ := by
    rw [← sum_map_omega0_opow_cnfExps ξ]
    exact le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  exact (opow_lt_opow_iff_right one_lt_omega0).1 (hle.trans_lt hξ)

/-- Prepending `ω ^ α` to an ordinal `ξ < ω ^ α` prepends `α` to `cnfExps ξ`. -/
theorem cnfExps_omega0_opow_add {α ξ : Ordinal.{u}} (hξ : ξ < ω ^ α) :
    cnfExps (ω ^ α + ξ) = α :: cnfExps ξ := by
  symm
  refine eq_cnfExps_of_isCNF ⟨?_, ?_⟩
  · rw [List.sortedGE_cons]
    exact ⟨fun e he ↦ (mem_cnfExps_lt_of_lt_omega0_opow hξ he).le, sortedGE_cnfExps ξ⟩
  · simp

/-! ### Examples and length characterizations -/

/-- The CNF of `0` is the empty list. -/
@[simp]
theorem cnfExps_zero : cnfExps (0 : Ordinal.{u}) = [] := by
  simp [cnfExps]

/-- The CNF of an additive principal ordinal `ω ^ α` is `[α]`. -/
@[simp]
theorem cnfExps_omega0_opow (α : Ordinal.{u}) : cnfExps (ω ^ α) = [α] := by
  symm
  refine eq_cnfExps_of_isCNF ⟨?_, by simp⟩
  simp [List.sortedGE_iff_pairwise]

/-- The CNF of a finite ordinal `n : ℕ` consists of `n` copies of `0`. -/
theorem cnfExps_natCast (n : ℕ) : cnfExps (n : Ordinal.{u}) = List.replicate n 0 := by
  symm
  refine eq_cnfExps_of_isCNF ⟨sortedGE_replicate n 0, ?_⟩
  simp [List.map_replicate, List.sum_replicate]

/-- The CNF of `1` is `[0]`. -/
@[simp]
theorem cnfExps_one : cnfExps (1 : Ordinal.{u}) = [0] := by
  simpa using cnfExps_omega0_opow 0

/-- An ordinal has empty CNF exponent list if and only if it is `0`. -/
theorem cnfExps_eq_nil_iff {β : Ordinal.{u}} : cnfExps β = [] ↔ β = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← sum_map_omega0_opow_cnfExps β, h, List.map_nil, List.sum_nil]

/-- An ordinal has CNF length `0` if and only if it is `0`. -/
theorem cnfExps_length_eq_zero_iff {β : Ordinal.{u}} : (cnfExps β).length = 0 ↔ β = 0 := by
  rw [List.length_eq_zero_iff, cnfExps_eq_nil_iff]

/-- An ordinal has CNF length `1` if and only if it is additive principal. -/
theorem cnfExps_length_eq_one_iff {β : Ordinal.{u}} :
    (cnfExps β).length = 1 ↔ IsAdditivePrincipal β := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨α, hα⟩ := List.length_eq_one_iff.1 h
    have hβ : β = ω ^ α := by
      rw [← sum_map_omega0_opow_cnfExps β, hα]
      simp
    rw [hβ]
    exact isAdditivePrincipal_omega0_opow α
  · obtain ⟨α, rfl⟩ := isAdditivePrincipal_iff_exists_omega0_opow.1 h
    simp

/-- An ordinal has CNF length at least `2` if and only if it is non-zero and not additive
principal. -/
theorem two_le_length_cnfExps_iff {β : Ordinal.{u}} :
    2 ≤ (cnfExps β).length ↔ β ≠ 0 ∧ ¬ Ordinal.IsPrincipal (· + ·) β := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hnp⟩ ↦ ?_⟩
  · have hne0 : (cnfExps β).length ≠ 0 := by omega
    have hne1 : (cnfExps β).length ≠ 1 := by omega
    have hβ0 : β ≠ 0 := mt cnfExps_length_eq_zero_iff.2 hne0
    have hap : ¬ IsAdditivePrincipal β := mt cnfExps_length_eq_one_iff.2 hne1
    refine ⟨hβ0, fun hp ↦ hap ⟨pos_iff_ne_zero.2 hβ0, hp⟩⟩
  · have hne0 : (cnfExps β).length ≠ 0 := mt cnfExps_length_eq_zero_iff.1 h0
    have hne1 : (cnfExps β).length ≠ 1 := by
      intro h1
      exact hnp (cnfExps_length_eq_one_iff.1 h1).2
    omega

/-! ### Head and tail of an ordinal in CNF -/

/-- The CNF head `β_H` of an ordinal `β`, defined as the leading power `ω ^ log ω β`. -/
noncomputable def cnfHead (β : Ordinal.{u}) : Ordinal.{u} :=
  ω ^ Ordinal.log ω β

/-- The CNF tail `β_T` of an ordinal `β`, defined as `β - ω ^ log ω β`. -/
noncomputable def cnfTail (β : Ordinal.{u}) : Ordinal.{u} :=
  β - ω ^ Ordinal.log ω β

/-- Unfolding identity for `cnfHead`. -/
theorem cnfHead_def (β : Ordinal.{u}) : cnfHead β = ω ^ Ordinal.log ω β := by
  rw [cnfHead]

/-- Unfolding identity for `cnfTail`. -/
theorem cnfTail_def (β : Ordinal.{u}) : cnfTail β = β - ω ^ Ordinal.log ω β := by
  rw [cnfTail]

/-- Head/tail additive decomposition: `cnfHead β + cnfTail β = β` for every non-zero ordinal `β`. -/
theorem cnfHead_add_cnfTail {β : Ordinal.{u}} (h0 : β ≠ 0) : cnfHead β + cnfTail β = β :=
  Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h0)

private theorem log_omega0_eq_of_isCNF_cons {β β₁ : Ordinal.{u}} {rest : List Ordinal.{u}}
    (h : IsCNF β (β₁ :: rest)) : Ordinal.log ω β = β₁ := by
  have hβ : β = ω ^ β₁ + (rest.map (ω ^ ·)).sum := by
    rw [← h.2, List.map_cons, List.sum_cons]
  have hβ0 : β ≠ 0 := by
    rw [hβ]
    exact (lt_of_lt_of_le (opow_pos β₁ omega0_pos) le_self_add).ne'
  refine (Ordinal.log_eq_iff one_lt_omega0 hβ0 β₁).2 ⟨?_, ?_⟩
  · rw [hβ]
    exact le_self_add
  · rw [hβ]
    refine isPrincipal_add_omega0_opow (β₁ + 1) ?_ ?_
    · exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one β₁)
    · refine sum_map_omega0_opow_lt fun x hx ↦ ?_
      exact lt_of_le_of_lt ((List.sortedGE_cons.1 h.1).1 x hx) (lt_add_one β₁)

/-- When `cnfExps β = β₁ :: rest`, the CNF head of `β` equals `ω ^ β₁`. -/
theorem cnfHead_eq_of_cnfExps_eq_cons {β β₁ : Ordinal.{u}} {rest : List Ordinal.{u}}
    (h : cnfExps β = β₁ :: rest) : cnfHead β = ω ^ β₁ := by
  have hcnf : IsCNF β (β₁ :: rest) := h ▸ isCNF_cnfExps β
  rw [cnfHead, log_omega0_eq_of_isCNF_cons hcnf]

/-- When `cnfExps β = β₁ :: rest`, the CNF tail of `β` equals `∑ e ∈ rest, ω ^ e`. -/
theorem cnfTail_eq_of_cnfExps_eq_cons {β β₁ : Ordinal.{u}} {rest : List Ordinal.{u}}
    (h : cnfExps β = β₁ :: rest) : cnfTail β = (rest.map (ω ^ ·)).sum := by
  have hcnf : IsCNF β (β₁ :: rest) := h ▸ isCNF_cnfExps β
  rw [cnfTail, log_omega0_eq_of_isCNF_cons hcnf]
  apply Ordinal.sub_eq_of_add_eq
  rw [← hcnf.2, List.map_cons, List.sum_cons]

/-- For `2 ≤ (cnfExps β).length`, the CNF head equals `ω ^ β₁` where `β₁` is the leading exponent
of `cnfExps β`. -/
theorem cnfHead_eq_omega0_opow_head {β : Ordinal.{u}} (h : 2 ≤ (cnfExps β).length) :
    cnfHead β = ω ^ (cnfExps β).head (List.ne_nil_of_length_pos (by omega)) := by
  obtain ⟨β₁, rest, hlist⟩ : ∃ β₁ rest, cnfExps β = β₁ :: rest := by
    cases hlist : cnfExps β with
    | nil => simp [hlist] at h
    | cons β₁ rest => exact ⟨β₁, rest, rfl⟩
  simp only [hlist, List.head_cons]
  exact cnfHead_eq_of_cnfExps_eq_cons hlist

/-- The CNF tail of `β` equals the sum of `ω ^ e` over the tail of `cnfExps β`. -/
theorem cnfTail_eq_sum_tail (β : Ordinal.{u}) :
    cnfTail β = ((cnfExps β).tail.map (ω ^ ·)).sum := by
  cases hlist : cnfExps β with
  | nil =>
    have h0 : β = 0 := cnfExps_eq_nil_iff.1 hlist
    simp [h0, cnfTail]
  | cons β₁ rest =>
    simpa [hlist] using cnfTail_eq_of_cnfExps_eq_cons hlist

/-- If `β` has CNF length `1`, then `cnfTail β = 0`. -/
theorem cnfTail_eq_zero_of_length_eq_one {β : Ordinal.{u}} (h : (cnfExps β).length = 1) :
    cnfTail β = 0 := by
  obtain ⟨α, hα⟩ := List.length_eq_one_iff.1 h
  simp [cnfTail_eq_sum_tail, hα]

/-- If `β` has CNF length `1`, then `cnfHead β = β`. -/
theorem cnfHead_eq_self_of_length_eq_one {β : Ordinal.{u}} (h : (cnfExps β).length = 1) :
    cnfHead β = β := by
  have h0 : β ≠ 0 := (cnfExps_length_eq_one_iff.1 h).1.ne'
  simpa [cnfTail_eq_zero_of_length_eq_one h] using cnfHead_add_cnfTail h0

/-- The CNF head `cnfHead β` is strictly positive for every `β`. -/
theorem cnfHead_pos (β : Ordinal.{u}) : 0 < cnfHead β :=
  opow_pos _ omega0_pos

/-- Every ordinal has `1 ≤ cnfHead β`. -/
theorem one_le_cnfHead (β : Ordinal.{u}) : 1 ≤ cnfHead β :=
  Order.one_le_iff_pos.2 (cnfHead_pos β)

/-- When `2 ≤ (cnfExps β).length`, the CNF tail `cnfTail β` is strictly positive. -/
theorem cnfTail_pos {β : Ordinal.{u}} (h : 2 ≤ (cnfExps β).length) : 0 < cnfTail β := by
  obtain ⟨h0, hnp⟩ := two_le_length_cnfExps_iff.1 h
  refine pos_iff_ne_zero.2 fun htail ↦ hnp ?_
  have hβ : β = ω ^ Ordinal.log ω β := by
    conv_lhs => rw [← cnfHead_add_cnfTail h0, htail, add_zero]
    rfl
  rw [hβ]
  exact isPrincipal_add_omega0_opow _

/-- When `2 ≤ (cnfExps β).length`, the CNF head satisfies `cnfHead β < β`. -/
theorem cnfHead_lt_self {β : Ordinal.{u}} (h : 2 ≤ (cnfExps β).length) : cnfHead β < β := by
  obtain ⟨h0, _⟩ := two_le_length_cnfExps_iff.1 h
  calc
    cnfHead β < cnfHead β + cnfTail β := lt_add_of_pos_right _ (cnfTail_pos h)
    _ = β := cnfHead_add_cnfTail h0

/-- For every non-zero ordinal `β`, `cnfTail β < β`. -/
theorem cnfTail_lt_self_of_ne_zero {β : Ordinal.{u}} (h0 : β ≠ 0) : cnfTail β < β :=
  sub_omega0_opow_log_lt h0

/-- When `2 ≤ (cnfExps β).length`, the CNF tail satisfies `cnfTail β < β`. -/
theorem cnfTail_lt_self {β : Ordinal.{u}} (h : 2 ≤ (cnfExps β).length) : cnfTail β < β :=
  cnfTail_lt_self_of_ne_zero (two_le_length_cnfExps_iff.1 h).1

/-- Adding `1` appends exponent `0` to the CNF exponent list `cnfExps β`. -/
theorem cnfExps_add_one (β : Ordinal.{u}) : cnfExps (β + 1) = cnfExps β ++ [0] := by
  symm
  refine eq_cnfExps_of_isCNF ⟨?_, ?_⟩
  · rw [List.sortedGE_append]
    refine ⟨sortedGE_cnfExps β, by simp [List.sortedGE_iff_pairwise], fun a _ b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact zero_le
  · simp

/-- Adding `1` leaves `cnfHead` unchanged. -/
theorem cnfHead_add_one (β : Ordinal.{u}) : cnfHead (β + 1) = cnfHead β := by
  cases hlist : cnfExps β with
  | nil =>
    have h0 : β = 0 := cnfExps_eq_nil_iff.1 hlist
    simp [h0, cnfHead]
  | cons β₁ rest =>
    have h1 : cnfExps (β + 1) = β₁ :: (rest ++ [0]) := by
      rw [cnfExps_add_one, hlist, List.cons_append]
    rw [cnfHead_eq_of_cnfExps_eq_cons h1, cnfHead_eq_of_cnfExps_eq_cons hlist]

/-- For `1 ≤ β`, adding `1` increments the CNF tail by `1`. -/
theorem cnfTail_add_one {β : Ordinal.{u}} (hβ : 1 ≤ β) : cnfTail (β + 1) = cnfTail β + 1 := by
  have h0 : β ≠ 0 := (zero_lt_one.trans_le hβ).ne'
  have h0' : β + 1 ≠ 0 := (add_pos_of_right zero_lt_one β).ne'
  apply add_left_cancel (a := cnfHead (β + 1))
  rw [cnfHead_add_cnfTail h0', cnfHead_add_one, ← add_assoc, cnfHead_add_cnfTail h0]

/-- For `1 ≤ β`, the CNF of `β + 1` has at least two terms. -/
theorem two_le_length_cnfExps_add_one {β : Ordinal.{u}} (hβ : 1 ≤ β) :
    2 ≤ (cnfExps (β + 1)).length := by
  have h0 : β ≠ 0 := (zero_lt_one.trans_le hβ).ne'
  have hne : (cnfExps β).length ≠ 0 := mt cnfExps_length_eq_zero_iff.1 h0
  rw [cnfExps_add_one, List.length_append, List.length_singleton]
  omega

/-- Every natural number `n` has CNF head `1`. -/
theorem cnfHead_natCast (n : ℕ) : cnfHead (n : Ordinal.{u}) = 1 := by
  simp [cnfHead, log_eq_zero (natCast_lt_omega0 n)]

/-- Every successor natural number `b + 1` has CNF head `1`. -/
theorem cnfHead_natCast_add_one (b : ℕ) : cnfHead ((b + 1 : ℕ) : Ordinal.{u}) = 1 :=
  cnfHead_natCast (b + 1)

/-- Every successor natural number `b + 1` has CNF tail `b`. -/
theorem cnfTail_natCast_add_one (b : ℕ) : cnfTail ((b + 1 : ℕ) : Ordinal.{u}) = b := by
  rw [cnfTail, log_eq_zero (natCast_lt_omega0 (b + 1)), opow_zero, Nat.add_comm b 1,
    Nat.cast_add, Nat.cast_one, add_sub_cancel]

/-- For `1 ≤ b`, the natural number `b + 1` has CNF length at least `2`. -/
theorem two_le_length_cnfExps_natCast_add_one {b : ℕ} (hb : 1 ≤ b) :
    2 ≤ (cnfExps ((b + 1 : ℕ) : Ordinal.{u})).length := by
  rw [cnfExps_natCast, List.length_replicate]
  omega

/-- If a limit ordinal `β` has at least two CNF terms, its CNF tail is also a limit ordinal. -/
theorem isSuccLimit_cnfTail_of_isSuccLimit {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β)
    (h : 2 ≤ (cnfExps β).length) : Order.IsSuccLimit (cnfTail β) :=
  isSuccLimit_sub hlim.isSuccPrelimit (cnfHead_lt_self h)

/-- Every limit ordinal `β` has `ω ≤ cnfHead β`. -/
theorem omega0_le_cnfHead_of_isSuccLimit {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) :
    ω ≤ cnfHead β := by
  have hω : ω ≤ β := omega0_le_of_isSuccLimit hlim
  have hlog : 1 ≤ Ordinal.log ω β := by
    rw [← opow_le_iff_le_log one_lt_omega0 hlim.ne_bot, opow_one]
    exact hω
  rw [cnfHead]
  simpa only [opow_one] using opow_le_opow_right omega0_pos hlog

/-- Every limit ordinal `β` satisfies `1 < cnfHead β`. -/
theorem one_lt_cnfHead_of_isSuccLimit {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) :
    1 < cnfHead β :=
  one_lt_omega0.trans_le (omega0_le_cnfHead_of_isSuccLimit hlim)

private theorem cnfHead_add_lt_opow_succ_log {β ξ : Ordinal.{u}} (hξ : ξ < cnfTail β) :
    cnfHead β + ξ < ω ^ (Ordinal.log ω β + 1) := by
  have htail_pos : 0 < cnfTail β := (zero_le (a := ξ)).trans_lt hξ
  have hβ0 : β ≠ 0 := by
    intro h0
    subst h0
    simp [cnfTail] at htail_pos
  calc
    cnfHead β + ξ < cnfHead β + cnfTail β := (add_lt_add_iff_left (cnfHead β)).2 hξ
    _ = β := cnfHead_add_cnfTail hβ0
    _ < ω ^ (Ordinal.log ω β + 1) := by
      simpa only [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 β

/-- For any `ξ < cnfTail β`, the CNF head of `cnfHead β + ξ` equals `cnfHead β`. -/
theorem cnfHead_cnfHead_add {β ξ : Ordinal.{u}} (hξ : ξ < cnfTail β) :
    cnfHead (cnfHead β + ξ) = cnfHead β := by
  have hpos : cnfHead β + ξ ≠ 0 :=
    (lt_of_lt_of_le (cnfHead_pos β) le_self_add).ne'
  have hlog : Ordinal.log ω (cnfHead β + ξ) = Ordinal.log ω β := by
    rw [Ordinal.log_eq_iff one_lt_omega0 hpos]
    exact ⟨le_self_add, cnfHead_add_lt_opow_succ_log hξ⟩
  rw [cnfHead, hlog, cnfHead]

/-- For any `ξ < cnfTail β`, the CNF tail of `cnfHead β + ξ` equals `ξ`. -/
theorem cnfTail_cnfHead_add {β ξ : Ordinal.{u}} (hξ : ξ < cnfTail β) :
    cnfTail (cnfHead β + ξ) = ξ := by
  have hpos : cnfHead β + ξ ≠ 0 :=
    (lt_of_lt_of_le (cnfHead_pos β) le_self_add).ne'
  apply add_left_cancel (a := cnfHead (cnfHead β + ξ))
  rw [cnfHead_add_cnfTail hpos, cnfHead_cnfHead_add hξ]

/-- For `0 < ξ < cnfTail β`, the ordinal `cnfHead β + ξ` has CNF length at least `2`. -/
theorem two_le_length_cnfExps_cnfHead_add {β ξ : Ordinal.{u}} (h0 : 0 < ξ)
    (hξ : ξ < cnfTail β) : 2 ≤ (cnfExps (cnfHead β + ξ)).length := by
  rw [two_le_length_cnfExps_iff]
  refine ⟨(lt_of_lt_of_le (cnfHead_pos β) le_self_add).ne', fun hp ↦ ?_⟩
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with (hz | ⟨α, hα⟩)
  · exact (lt_of_lt_of_le (cnfHead_pos β) le_self_add).ne' hz
  · dsimp only at hα
    have hlog : Ordinal.log ω (cnfHead β + ξ) = α := by
      rw [← hα, log_opow one_lt_omega0]
    have hlt : cnfHead (cnfHead β + ξ) < cnfHead β + ξ := by
      rw [cnfHead_cnfHead_add hξ]
      exact lt_add_of_pos_right (cnfHead β) h0
    rw [cnfHead, hlog, ← hα] at hlt
    exact (lt_irrefl _ hlt).elim

end Papers.arxiv_2508_13334
