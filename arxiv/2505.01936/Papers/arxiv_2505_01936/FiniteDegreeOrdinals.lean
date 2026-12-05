module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.CantorNormalForm
public import Papers.arxiv_2505_01936.OrdinalEndomorphisms

import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ordinals of Finite Degree and Their Finite Condensation

Base-`ω` descending-list Cantor normal forms, ordinal degree (`ordDeg`, `finOrdDeg`), finite-degree
ordinals (`HasFiniteDeg`), `ω`-power absorption, and explicit formulas for `phiLeft omegaRON` and
`phiLeft oneRON` (`condenseOrd`) on finite-degree ordinals, anchored to §5 of
`linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`).

## Main declarations

- CNF: `cnfTerm`, `IsValidCNFList`, `cnfListEval`, `cnfListToFinsupp`, `cnfListOfOrdinal`,
  `cantorNormalForm_exists_unique`.
- Degree: `ordDeg`, `finOrdDeg`, `HasFiniteDeg`, `hasFiniteDeg_iff_ordDeg_lt_omega0`,
  `ordDeg_eq_natCast_finOrdDeg`, `finDegSum`, `eq_finDegSum_of_hasFiniteDeg`, `hasFiniteDeg_add`,
  `hasFiniteDeg_lexMul`.
- Absorption: `condenseOrd_omega0_pow_succ`, `omega0_pow_eq_lexMul_omega0_add`,
  `omega0_pow_add_omega0_pow_of_lt`, `lexMul_omega0_pow_add_of_lt`,
  `lexMul_natCast_initial_segment`.
- `phiLeft` action: `lexMul_omega0_eq_of_hasFiniteDeg`, `phiLeft_omegaRON_of_hasFiniteDeg`,
  `condenseOrd_add_of_isSuccLimit`, `condenseOrd_cnfListEval`, `condenseOrd_natCast`,
  `condenseOrd_of_hasFiniteDeg_pos`, `cnfCoeff_condenseOrd_zero`, `cnfCoeff_condenseOrd_succ`,
  `HasFiniteDeg.condenseOrd`, `HasFiniteDeg.phiLeft`, `finOrdDeg_condenseOrd_of_pos`.

## Source correspondence (`arXiv:2505.01936v4`, §5)

- `\label{Cantor normal form}` (L447–453): `cnfTerm`, `IsValidCNFList`, `cnfListEval`,
  `cnfListOfOrdinal`, `cantorNormalForm_exists_unique`.
- Degree & finite degree (L455–457): `ordDeg`, `finOrdDeg`, `HasFiniteDeg`, `finDegSum`,
  `hasFiniteDeg_iff_ordDeg_lt_omega0`, `eq_finDegSum_of_hasFiniteDeg`.
- `\label{omega left 1 reduces degree}` (L459–468): `condenseOrd_omega0_pow_succ`,
  `phiLeft_oneRON_omega0_pow_succ`.
- `\label{how powers of omega begin}` (L470–482): `omega0_pow_eq_lexMul_omega0_add`,
  `omega0_pow_orderIso_lexMul_omega0_add`.
- `\label{lower powers of omega coming before higher ones get combined}` (L484–494):
  `omega0_pow_add_omega0_pow_of_lt`.
- `\label{finitely many lower powers of omega coming before higher ones get combined}` (L496–515):
  `lexMul_omega0_pow_add_of_lt`, `add_lexMul_omega0_pow_of_lt_opow`.
- `\label{k alpha is an initial segment}` (L519–537): `lexMul_natCast_initial_segment`,
  `lexMul_natCast_le_of_hasFiniteDeg`.
- `\label{omega times CNF of finite degree}` (L539–553): `lexMul_omega0_eq_of_hasFiniteDeg`.
- `\label{left mult by omega mod fin on ordinals of finite VD-rank}` (L555–564):
  `phiLeft_omegaRON_of_hasFiniteDeg`, `phiLeft_omegaRON_eq_omega0_pow_ordDeg`.
- `\label{distribution of finite condensation over sums}` (L582–600): `condenseOrd_cnfListEval`.
- `\label{what finite condensation does to finite degree ordinals}` (L603–631):
  `condenseOrd_of_hasFiniteDeg_pos`, `phiLeft_oneRON_of_hasFiniteDeg_pos`,
  `condenseOrd_of_hasFiniteDeg_pos_finDegSum`, `cnfCoeff_condenseOrd_zero`,
  `cnfCoeff_condenseOrd_succ`, `cnfCoeff_condenseOrd_of_omega0_le`, `condenseOrd_natCast`,
  `HasFiniteDeg.condenseOrd`, `HasFiniteDeg.phiLeft`, `finOrdDeg_condenseOrd_of_pos`.

## Formalization Notes

- `\label{Cantor normal form}` (L452) writes `n_1 \neq 0` instead of `n_1, \dots, n_k \neq 0`;
  `IsValidCNFList` enforces `∀ p ∈ l, 0 < p.2` for uniqueness when `k ≥ 2`.
- L456 writes `n ≠ 0` for finite-degree CNFs, whereas L631 includes degree-`0` finite ordinals.
- `\label{omega times CNF of finite degree}` (L540) and
  `\label{left mult by omega mod fin on ordinals of finite VD-rank}` (L556) implicitly assume
  `0 < α`; at `α = 0`, `lexMul ω 0 = 0` and `phiLeft omegaRON 0 = 0` (`phiLeft_omegaRON_zero`).
- `\label{distribution of finite condensation over sums}` (L583, L594) invokes `α_1 ≥ 1` at cons
  steps `p :: q :: t`; `k = 1` needs no sum split.
- L612 cites "Corollary \ref{distribution of finite condensation over sums}" for the lemma.
-/

public section

namespace Papers.arxiv_2505_01936

universe u

section CantorNormalFormList

/-- A single base-`ω` Cantor normal form term `lexMul n (ω ^ e)` (`ω ^ e * n`). -/
noncomputable def cnfTerm (e : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  lexMul (n : Ordinal.{u}) (Ordinal.omega0 ^ e)
/-- Definitional formula for `cnfTerm`. -/
theorem cnfTerm_def (e : Ordinal.{u}) (n : ℕ) :
    cnfTerm e n = lexMul (n : Ordinal.{u}) (Ordinal.omega0 ^ e) := by rfl
/-- `cnfTerm e n` equals `Ordinal.cnfEval (Finsupp.single e n)`. -/
theorem cnfTerm_eq_cnfEval_single (e : Ordinal.{u}) (n : ℕ) :
    cnfTerm e n = Ordinal.cnfEval (Finsupp.single e n) := by simp [cnfTerm_def, lexMul_def]
/-- `Ordinal.cnfEval (Finsupp.single e n)` expressed using `lexMul`. -/
theorem cnfEval_single_eq_lexMul (e : Ordinal.{u}) (n : ℕ) :
    Ordinal.cnfEval (Finsupp.single e n) = lexMul (n : Ordinal.{u}) (Ordinal.omega0 ^ e) := by
  rw [Ordinal.cnfEval_single, ← lexMul_def]
/-- `Ordinal.cnfEval` splitting at a top monomial `Finsupp.single e n + f` via `lexMul`. -/
theorem cnfEval_single_add'_eq_lexMul {e : Ordinal.{u}} {n : ℕ} {f : Ordinal.{u} →₀ ℕ}
    (hf : ∀ c ∈ f.support, c < e) : Ordinal.cnfEval (Finsupp.single e n + f) =
      lexMul (n : Ordinal.{u}) (Ordinal.omega0 ^ e) + Ordinal.cnfEval f := by
  rw [Ordinal.cnfEval_single_add' hf, ← lexMul_def]
/-- `Ordinal.cnfCoeff` of a single `lexMul` monomial `lexMul n (ω ^ e)`. -/
@[simp, grind =] theorem cnfCoeff_lexMul_omega0_pow (e : Ordinal.{u}) (n : ℕ) :
    Ordinal.cnfCoeff (lexMul (n : Ordinal.{u}) (Ordinal.omega0 ^ e)) = Finsupp.single e n := by
  rw [lexMul_def, Ordinal.cnfCoeff_omega0_opow_mul_natCast]

/-- Valid base-`ω` CNF lists `(e_i, n_i)` with strictly decreasing exponents and `0 < n_i`. -/
def IsValidCNFList (l : List (Ordinal.{u} × ℕ)) : Prop :=
  l.IsChain (fun a b ↦ b.1 < a.1) ∧ ∀ p ∈ l, 0 < p.2
/-- Definitional formula for `IsValidCNFList`. -/
theorem isValidCNFList_def (l : List (Ordinal.{u} × ℕ)) :
    IsValidCNFList l = (l.IsChain (fun a b ↦ b.1 < a.1) ∧ ∀ p ∈ l, 0 < p.2) := by rfl
/-- Characterization of `IsValidCNFList`. -/
theorem isValidCNFList_iff (l : List (Ordinal.{u} × ℕ)) :
    IsValidCNFList l ↔ l.IsChain (fun a b ↦ b.1 < a.1) ∧ ∀ p ∈ l, 0 < p.2 := Iff.rfl

private instance : Trans (fun a b : Ordinal.{u} × ℕ ↦ b.1 < a.1)
    (fun a b : Ordinal.{u} × ℕ ↦ b.1 < a.1) (fun a b : Ordinal.{u} × ℕ ↦ b.1 < a.1) :=
  ⟨fun hab hbc ↦ hbc.trans hab⟩

/-- The empty list is a valid Cantor normal form list. -/
@[simp] theorem isValidCNFList_nil : IsValidCNFList ([] : List (Ordinal.{u} × ℕ)) :=
  ⟨List.isChain_nil, fun _ h ↦ by simp at h⟩
/-- Characterization of `IsValidCNFList (p :: l)`. -/
theorem isValidCNFList_cons {p : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)} :
    IsValidCNFList (p :: l) ↔ 0 < p.2 ∧ (∀ q ∈ l, q.1 < p.1) ∧ IsValidCNFList l := by
  rw [isValidCNFList_def, isValidCNFList_def, List.isChain_iff_pairwise,
    List.isChain_iff_pairwise, List.pairwise_cons, List.forall_mem_cons]; tauto
/-- Any tail of a valid Cantor normal form list is valid. -/
theorem isValidCNFList_tail {p : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)}
    (h : IsValidCNFList (p :: l)) : IsValidCNFList l := (isValidCNFList_cons.mp h).2.2
/-- Every element in the tail of `p :: l` has exponent strictly smaller than `p.1`. -/
theorem IsValidCNFList.fst_lt_of_mem {p q : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)}
    (h : IsValidCNFList (p :: l)) (hq : q ∈ l) : q.1 < p.1 := (isValidCNFList_cons.mp h).2.1 q hq

/-- Evaluation of a list of base-`ω` Cantor normal form terms as an ordinal sum. -/
noncomputable def cnfListEval (l : List (Ordinal.{u} × ℕ)) : Ordinal.{u} :=
  (l.map fun p ↦ lexMul (p.2 : Ordinal.{u}) (Ordinal.omega0 ^ p.1)).sum
/-- Definitional formula for `cnfListEval`. -/
theorem cnfListEval_def (l : List (Ordinal.{u} × ℕ)) :
    cnfListEval l = (l.map fun p ↦ lexMul (p.2 : Ordinal.{u}) (Ordinal.omega0 ^ p.1)).sum := by
  rfl
/-- Evaluation of the empty Cantor normal form list is `0`. -/
@[simp, grind =] theorem cnfListEval_nil :
    cnfListEval ([] : List (Ordinal.{u} × ℕ)) = 0 := by simp [cnfListEval_def]
/-- Evaluation of a cons Cantor normal form list. -/
@[simp, grind =] theorem cnfListEval_cons (p : Ordinal.{u} × ℕ) (l : List (Ordinal.{u} × ℕ)) :
    cnfListEval (p :: l) =
      lexMul (p.2 : Ordinal.{u}) (Ordinal.omega0 ^ p.1) + cnfListEval l := by simp [cnfListEval_def]

/-- Conversion from a list of `(exponent, coefficient)` pairs to `Ordinal →₀ ℕ`. -/
noncomputable def cnfListToFinsupp (l : List (Ordinal.{u} × ℕ)) : Ordinal.{u} →₀ ℕ :=
  (l.map fun p ↦ Finsupp.single p.1 p.2).sum
/-- Definitional formula for `cnfListToFinsupp`. -/
theorem cnfListToFinsupp_def (l : List (Ordinal.{u} × ℕ)) :
    cnfListToFinsupp l = (l.map fun p ↦ Finsupp.single p.1 p.2).sum := by rfl
/-- `cnfListToFinsupp [] = 0`. -/
@[simp, grind =] theorem cnfListToFinsupp_nil :
    cnfListToFinsupp ([] : List (Ordinal.{u} × ℕ)) = 0 := by simp [cnfListToFinsupp_def]
/-- `cnfListToFinsupp (p :: l) = Finsupp.single p.1 p.2 + cnfListToFinsupp l`. -/
@[simp, grind =] theorem cnfListToFinsupp_cons (p : Ordinal.{u} × ℕ) (l : List (Ordinal.{u} × ℕ)) :
    cnfListToFinsupp (p :: l) =
      Finsupp.single p.1 p.2 + cnfListToFinsupp l := by simp [cnfListToFinsupp_def]

private lemma mem_support_cnfListToFinsupp {l : List (Ordinal.{u} × ℕ)} {c : Ordinal.{u}}
    (hc : c ∈ (cnfListToFinsupp l).support) : ∃ p ∈ l, c = p.1 := by
  induction l with
  | nil => simp at hc
  | cons q t ih =>
    rcases Finset.mem_union.mp (Finsupp.support_add (cnfListToFinsupp_cons q t ▸ hc)) with h₁ | h₂
    · exact ⟨q, List.mem_cons_self, Finset.mem_singleton.mp (Finsupp.support_single_subset h₁)⟩
    · obtain ⟨r, hr, rfl⟩ := ih h₂; exact ⟨r, List.mem_cons_of_mem q hr, rfl⟩

/-- On valid CNF lists `l`, `cnfListEval l = Ordinal.cnfEval (cnfListToFinsupp l)`. -/
theorem cnfListEval_eq_cnfEval_cnfListToFinsupp {l : List (Ordinal.{u} × ℕ)}
    (hl : IsValidCNFList l) : cnfListEval l = Ordinal.cnfEval (cnfListToFinsupp l) := by
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [cnfListEval_cons, cnfListToFinsupp_cons, cnfEval_single_add'_eq_lexMul (fun c hc ↦
      let ⟨_, hq, hcq⟩ := mem_support_cnfListToFinsupp hc; hcq ▸ hl.fst_lt_of_mem hq),
      ih (isValidCNFList_tail hl)]
/-- Extracting `Ordinal.cnfCoeff` from `cnfListEval l` yields `cnfListToFinsupp l`. -/
theorem cnfCoeff_cnfListEval {l : List (Ordinal.{u} × ℕ)} (hl : IsValidCNFList l) :
    Ordinal.cnfCoeff (cnfListEval l) = cnfListToFinsupp l := by
  rw [cnfListEval_eq_cnfEval_cnfListToFinsupp hl, Ordinal.cnfCoeff_cnfEval]
/-- `Ordinal.cnfEquiv` sends `cnfListEval l` to `cnfListToFinsupp l` on valid lists. -/
theorem cnfEquiv_cnfListEval {l : List (Ordinal.{u} × ℕ)} (hl : IsValidCNFList l) :
    Ordinal.cnfEquiv (cnfListEval l) = cnfListToFinsupp l := by
  rw [Ordinal.cnfEquiv_apply, cnfCoeff_cnfListEval hl]

private lemma cnfListToFinsupp_eq_zero_of_lt {l : List (Ordinal.{u} × ℕ)} {e : Ordinal.{u}}
    (h : ∀ q ∈ l, q.1 < e) : cnfListToFinsupp l e = 0 :=
  Finsupp.notMem_support_iff.mp fun hc ↦
    let ⟨_, hq, hqe⟩ := mem_support_cnfListToFinsupp hc; (h _ hq).ne hqe.symm

private lemma cnfListToFinsupp_cons_apply_self {p : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)}
    (hl : IsValidCNFList (p :: l)) : cnfListToFinsupp (p :: l) p.1 = p.2 := by
  rw [cnfListToFinsupp_cons, Finsupp.add_apply, Finsupp.single_eq_same,
    cnfListToFinsupp_eq_zero_of_lt (fun _ hq ↦ hl.fst_lt_of_mem hq), add_zero]

private lemma cnfListToFinsupp_cons_ne_zero {p : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)}
    (hl : IsValidCNFList (p :: l)) : cnfListToFinsupp (p :: l) ≠ 0 := fun h0 ↦
  (isValidCNFList_cons.mp hl).1.ne' <| by
    have hv := DFunLike.congr_fun h0 p.1
    rwa [cnfListToFinsupp_cons_apply_self hl, Finsupp.zero_apply] at hv

private lemma cnfListToFinsupp_ne_zero_le {p : Ordinal.{u} × ℕ} {l : List (Ordinal.{u} × ℕ)}
    (hl : IsValidCNFList (p :: l)) {e : Ordinal.{u}} (he : cnfListToFinsupp (p :: l) e ≠ 0) :
    e ≤ p.1 := by
  by_contra! hgt
  rw [cnfListToFinsupp_cons, Finsupp.add_apply, Finsupp.single_eq_of_ne hgt.ne',
    cnfListToFinsupp_eq_zero_of_lt (fun _ hq ↦ (hl.fst_lt_of_mem hq).trans hgt), add_zero] at he
  exact he rfl

/-- Two valid Cantor normal form lists with equal `cnfListToFinsupp` are equal. -/
theorem cnfList_eq_of_cnfListToFinsupp_eq {l₁ l₂ : List (Ordinal.{u} × ℕ)}
    (h₁ : IsValidCNFList l₁) (h₂ : IsValidCNFList l₂)
    (heq : cnfListToFinsupp l₁ = cnfListToFinsupp l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons _ _ => exact (cnfListToFinsupp_cons_ne_zero h₂ (by simp [← heq])).elim
  | cons p₁ t₁ ih => cases l₂ with
    | nil => exact (cnfListToFinsupp_cons_ne_zero h₁ (by simp [heq])).elim
    | cons p₂ t₂ =>
      have hfst : p₁.1 = p₂.1 := le_antisymm
        (cnfListToFinsupp_ne_zero_le h₂ <|
          heq ▸ cnfListToFinsupp_cons_apply_self h₁ ▸ (isValidCNFList_cons.mp h₁).1.ne')
        (cnfListToFinsupp_ne_zero_le h₁ <|
          heq.symm ▸ cnfListToFinsupp_cons_apply_self h₂ ▸ (isValidCNFList_cons.mp h₂).1.ne')
      have hsnd : p₁.2 = p₂.2 := by
        have hv := DFunLike.congr_fun heq p₁.1
        rwa [cnfListToFinsupp_cons_apply_self h₁, hfst, cnfListToFinsupp_cons_apply_self h₂] at hv
      obtain rfl : p₁ = p₂ := Prod.ext hfst hsnd
      rw [cnfListToFinsupp_cons, cnfListToFinsupp_cons] at heq
      exact congrArg (p₁ :: ·)
        (ih (isValidCNFList_tail h₁) (isValidCNFList_tail h₂) (add_left_cancel heq))

/-- `cnfListEval` is injective on valid Cantor normal form lists. -/
theorem cnfListEval_injective_on_valid {l₁ l₂ : List (Ordinal.{u} × ℕ)}
    (h₁ : IsValidCNFList l₁) (h₂ : IsValidCNFList l₂)
    (heval : cnfListEval l₁ = cnfListEval l₂) : l₁ = l₂ :=
  cnfList_eq_of_cnfListToFinsupp_eq h₁ h₂ <| Ordinal.cnfEval_inj.mp <| by
    rwa [← cnfListEval_eq_cnfEval_cnfListToFinsupp h₁, ← cnfListEval_eq_cnfEval_cnfListToFinsupp h₂]

/-- Canonical descending Cantor normal form list of an ordinal `α : Ordinal.{u}`. -/
noncomputable def cnfListOfOrdinal (α : Ordinal.{u}) : List (Ordinal.{u} × ℕ) :=
  (Ordinal.CNF Ordinal.omega0 α).map fun p ↦ (p.1, p.2.card.toNat)
/-- Definitional formula for `cnfListOfOrdinal`. -/
theorem cnfListOfOrdinal_def (α : Ordinal.{u}) : cnfListOfOrdinal α =
    (Ordinal.CNF Ordinal.omega0 α).map fun p ↦ (p.1, p.2.card.toNat) := by rfl
/-- Canonical descending Cantor normal form list of `0` is empty. -/
@[simp, grind =] theorem cnfListOfOrdinal_zero :
    cnfListOfOrdinal (0 : Ordinal.{u}) = [] := by simp [cnfListOfOrdinal_def]

/-- `cnfListOfOrdinal α` is always a valid Cantor normal form list. -/
theorem isValidCNFList_cnfListOfOrdinal (α : Ordinal.{u}) :
    IsValidCNFList (cnfListOfOrdinal α) := by
  rw [cnfListOfOrdinal_def, isValidCNFList_def]; refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [List.isChain_map]; have h := Ordinal.CNF.sortedGT Ordinal.omega0 α
    rwa [List.sortedGT_iff_isChain, List.isChain_map] at h
  · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp)
    have hne : n ≠ 0 := fun h0 ↦ (Ordinal.CNF.snd_pos hp).ne' (by rwa [h0, Nat.cast_zero] at hn)
    simpa [hn, Ordinal.card_nat, Cardinal.toNat_natCast] using Nat.pos_of_ne_zero hne

private lemma cnfListEval_map_toNat_eq_foldr (l : List (Ordinal.{u} × Ordinal.{u}))
    (hl : ∀ p ∈ l, p.2 < Ordinal.omega0) : cnfListEval (l.map fun p ↦ (p.1, p.2.card.toNat)) =
      l.foldr (fun p r ↦ Ordinal.omega0 ^ p.1 * p.2 + r) 0 := by
  induction l with
  | nil => simp
  | cons p t ih =>
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hl p List.mem_cons_self)
    rw [List.map_cons, cnfListEval_cons, List.foldr_cons,
      ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)), hn, Ordinal.card_nat,
      Cardinal.toNat_natCast, lexMul_def]

/-- Evaluating `cnfListOfOrdinal α` recovers `α`. -/
@[simp, grind =] theorem cnfListEval_cnfListOfOrdinal (α : Ordinal.{u}) :
    cnfListEval (cnfListOfOrdinal α) = α := by
  rw [cnfListOfOrdinal_def,
    cnfListEval_map_toNat_eq_foldr _ (fun _ hp ↦ Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp),
    Ordinal.CNF.foldr]
/-- `cnfListToFinsupp (cnfListOfOrdinal α)` equals `Ordinal.cnfCoeff α`. -/
theorem cnfListToFinsupp_cnfListOfOrdinal (α : Ordinal.{u}) :
    cnfListToFinsupp (cnfListOfOrdinal α) = Ordinal.cnfCoeff α := by
  rw [← cnfCoeff_cnfListEval (isValidCNFList_cnfListOfOrdinal α), cnfListEval_cnfListOfOrdinal]
/-- Characterization of `l = cnfListOfOrdinal α` via `IsValidCNFList` and `cnfListEval`. -/
theorem cnfListOfOrdinal_eq_iff {α : Ordinal.{u}} {l : List (Ordinal.{u} × ℕ)}
    (hl : IsValidCNFList l) : l = cnfListOfOrdinal α ↔ cnfListEval l = α :=
  ⟨fun h ↦ h ▸ cnfListEval_cnfListOfOrdinal α, fun heval ↦ cnfListEval_injective_on_valid hl
    (isValidCNFList_cnfListOfOrdinal α) (heval.trans (cnfListEval_cnfListOfOrdinal α).symm)⟩
/-- Cantor Normal Form Theorem: every `α : Ordinal.{u}` has a
unique valid descending base-`ω` list representation evaluating to `α`. -/
theorem cantorNormalForm_exists_unique (α : Ordinal.{u}) :
    ∃! l : List (Ordinal.{u} × ℕ), IsValidCNFList l ∧ cnfListEval l = α :=
  ⟨cnfListOfOrdinal α, ⟨isValidCNFList_cnfListOfOrdinal α, cnfListEval_cnfListOfOrdinal α⟩,
    fun _ ⟨hl, heval⟩ ↦ (cnfListOfOrdinal_eq_iff hl).mpr heval⟩

end CantorNormalFormList

section DegreeAndFiniteDegree

/-- The ordinal degree `ordDeg α = Ordinal.log ω α` of an ordinal `α`. -/
noncomputable def ordDeg (α : Ordinal.{u}) : Ordinal.{u} := Ordinal.log Ordinal.omega0 α
/-- Definitional formula for `ordDeg`. -/
theorem ordDeg_def (α : Ordinal.{u}) : ordDeg α = Ordinal.log Ordinal.omega0 α := by rfl
/-- The natural-number degree `finOrdDeg α = (ordDeg α).card.toNat` (valid when `ordDeg α < ω`). -/
noncomputable def finOrdDeg (α : Ordinal.{u}) : ℕ := (ordDeg α).card.toNat
/-- Definitional formula for `finOrdDeg`. -/
theorem finOrdDeg_def (α : Ordinal.{u}) : finOrdDeg α = (ordDeg α).card.toNat := by rfl

/-- Predicate expressing that an ordinal `α` has finite degree (`α < ω ^ ω`). -/
def HasFiniteDeg (α : Ordinal.{u}) : Prop :=
  α < (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})
/-- Definitional formula for `HasFiniteDeg`. -/
theorem hasFiniteDeg_def (α : Ordinal.{u}) :
    HasFiniteDeg α = (α < (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})) := by
  rfl
/-- Characterization of `HasFiniteDeg α` as `α < ω ^ ω`. -/
@[simp, grind =] theorem hasFiniteDeg_iff {α : Ordinal.{u}} :
    HasFiniteDeg α ↔ α < (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}) := Iff.rfl
/-- An ordinal `α` has finite degree iff `ordDeg α < ω`. -/
theorem hasFiniteDeg_iff_ordDeg_lt_omega0 {α : Ordinal.{u}} :
    HasFiniteDeg α ↔ ordDeg α < Ordinal.omega0 :=
  Ordinal.lt_opow_iff_log_lt' Ordinal.one_lt_omega0 Ordinal.omega0_ne_zero
/-- An ordinal `α` has finite degree iff all support exponents of `cnfCoeff α` are `< ω`. -/
theorem hasFiniteDeg_iff_mem_support_lt_omega0 {α : Ordinal.{u}} : HasFiniteDeg α ↔
    ∀ e ∈ (Ordinal.cnfCoeff α).support, e < Ordinal.omega0 :=
  Ordinal.lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt

/-- An ordinal `α` has finite degree iff `α < ω ^ (n : ℕ)` for some `n : ℕ`. -/
theorem hasFiniteDeg_iff_exists_lt_omega0_pow_nat {α : Ordinal.{u}} :
    HasFiniteDeg α ↔ ∃ n : ℕ, α < (Ordinal.omega0 : Ordinal.{u}) ^ n := by
  rw [hasFiniteDeg_iff,
    Ordinal.lt_opow_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0]
  refine ⟨fun ⟨e, he, hα⟩ ↦ ?_, fun ⟨n, hα⟩ ↦ ⟨n, Ordinal.natCast_lt_omega0 n, by simpa using hα⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp he; exact ⟨n, by simpa using hα⟩

/-- When `HasFiniteDeg α` holds, `ordDeg α` equals `(finOrdDeg α : Ordinal.{u})`. -/
theorem ordDeg_eq_natCast_finOrdDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    ordDeg α = (finOrdDeg α : Ordinal.{u}) := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hasFiniteDeg_iff_ordDeg_lt_omega0.mp hα)
  rw [finOrdDeg_def, hn, Ordinal.card_nat, Cardinal.toNat_natCast]

private lemma lt_omega0_pow_finOrdDeg_succ {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    α < (Ordinal.omega0 : Ordinal.{u}) ^ ((finOrdDeg α + 1 : ℕ) : Ordinal.{u}) := by
  rw [Nat.cast_add_one, ← ordDeg_eq_natCast_finOrdDeg hα]
  exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α

/-- `ordDeg` is monotone on ordinals. -/
theorem ordDeg_mono : Monotone ordDeg.{u} := fun _ _ h ↦ Ordinal.log_mono_right Ordinal.omega0 h
/-- Pointwise monotonicity of `finOrdDeg` when `HasFiniteDeg β` holds. -/
theorem finOrdDeg_le_finOrdDeg {α β : Ordinal.{u}} (h : α ≤ β) (hβ : HasFiniteDeg β) :
    finOrdDeg α ≤ finOrdDeg β := by
  rw [← Nat.cast_le (α := Ordinal.{u}), ← ordDeg_eq_natCast_finOrdDeg (h.trans_lt hβ),
    ← ordDeg_eq_natCast_finOrdDeg hβ]
  exact ordDeg_mono h
/-- Downward closure of `HasFiniteDeg` under `≤`. -/
theorem hasFiniteDeg_of_le {α β : Ordinal.{u}} (hαβ : α ≤ β) (hβ : HasFiniteDeg β) :
    HasFiniteDeg α := hαβ.trans_lt hβ
/-- `ordDeg 0 = 0`. -/
@[simp, grind =] theorem ordDeg_zero : ordDeg (0 : Ordinal.{u}) = 0 := Ordinal.log_zero_right _
/-- `finOrdDeg 0 = 0`. -/
@[simp, grind =] theorem finOrdDeg_zero : finOrdDeg (0 : Ordinal.{u}) = 0 := by simp [finOrdDeg_def]
/-- Every natural number has `ordDeg` equal to `0`. -/
@[simp, grind =] theorem ordDeg_natCast (n : ℕ) : ordDeg (n : Ordinal.{u}) = 0 :=
  Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 n)
/-- Every natural number has `finOrdDeg` equal to `0`. -/
@[simp, grind =] theorem finOrdDeg_natCast (n : ℕ) :
    finOrdDeg (n : Ordinal.{u}) = 0 := by simp [finOrdDeg_def]
/-- `ordDeg (ω ^ e) = e` for every ordinal `e`. -/
@[simp, grind =] theorem ordDeg_omega0_pow (e : Ordinal.{u}) :
    ordDeg ((Ordinal.omega0 : Ordinal.{u}) ^ e) = e := Ordinal.log_opow Ordinal.one_lt_omega0 e
/-- `ordDeg (ω ^ n) = n` for every natural number `n`. -/
@[simp, grind =] theorem ordDeg_omega0_pow_nat (n : ℕ) :
    ordDeg ((Ordinal.omega0 : Ordinal.{u}) ^ n) = (n : Ordinal.{u}) := by
  rw [← Ordinal.opow_natCast, ordDeg_omega0_pow]
/-- `finOrdDeg (ω ^ n) = n` for every natural number `n`. -/
@[simp, grind =] theorem finOrdDeg_omega0_pow (n : ℕ) :
    finOrdDeg ((Ordinal.omega0 : Ordinal.{u}) ^ n) = n := by simp [finOrdDeg_def]
/-- `ordDeg (lexMul b (ω ^ e)) = e` when `b ≠ 0`. -/
theorem ordDeg_omega0_pow_mul_natCast {e : Ordinal.{u}} {b : ℕ} (hb : b ≠ 0) :
    ordDeg (lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ e)) = e := by
  rw [ordDeg_def, lexMul_def,
    Ordinal.log_opow_mul Ordinal.one_lt_omega0 e (Nat.cast_ne_zero.mpr hb),
    Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 b), add_zero]
/-- `finOrdDeg (lexMul b (ω ^ n)) = n` when `b ≠ 0`. -/
theorem finOrdDeg_lexMul_omega0_pow {n b : ℕ} (hb : b ≠ 0) :
    finOrdDeg (lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ n)) = n := by
  rw [finOrdDeg_def, ← Ordinal.opow_natCast, ordDeg_omega0_pow_mul_natCast hb, Ordinal.card_nat,
    Cardinal.toNat_natCast]
/-- `0` has finite degree. -/
theorem hasFiniteDeg_zero : HasFiniteDeg (0 : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
/-- Every finite power `ω ^ n` (`n : ℕ`) has finite degree. -/
theorem hasFiniteDeg_omega0_pow (n : ℕ) : HasFiniteDeg ((Ordinal.omega0 : Ordinal.{u}) ^ n) :=
  hasFiniteDeg_iff_ordDeg_lt_omega0.mpr (ordDeg_omega0_pow_nat n ▸ Ordinal.natCast_lt_omega0 n)

/-- Polynomial-style finite-degree sum `c n * ω^n + c (n-1) * ω^(n-1) + ... + c 0`. -/
noncomputable def finDegSum (c : ℕ → ℕ) (n : ℕ) : Ordinal.{u} :=
  ((List.range (n + 1)).reverse.map fun i ↦ lexMul (c i : Ordinal.{u}) (Ordinal.omega0 ^ i)).sum
/-- Definitional formula for `finDegSum`. -/
theorem finDegSum_def (c : ℕ → ℕ) (n : ℕ) : finDegSum c n = ((List.range (n + 1)).reverse.map
    fun i ↦ lexMul (c i : Ordinal.{u}) (Ordinal.omega0 ^ i)).sum := by rfl
/-- Base step `finDegSum c 0 = c 0`. -/
@[simp, grind =] theorem finDegSum_zero (c : ℕ → ℕ) :
    finDegSum c 0 = (c 0 : Ordinal.{u}) := by rw [finDegSum_def]; simp [lexMul_one_right]
/-- Recursive step `finDegSum c (n + 1) = lexMul (c (n + 1)) (ω ^ (n + 1)) + finDegSum c n`. -/
theorem finDegSum_succ (c : ℕ → ℕ) (n : ℕ) : finDegSum c (n + 1) =
    lexMul (c (n + 1) : Ordinal.{u}) (Ordinal.omega0 ^ (n + 1)) + finDegSum c n := by
  rw [finDegSum_def, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.sum_cons, finDegSum_def]

/-- Every `finDegSum c n` is strictly bounded by `ω ^ (n + 1)`. -/
theorem finDegSum_lt_omega0_pow_succ (c : ℕ → ℕ) (n : ℕ) :
    finDegSum c n < (Ordinal.omega0 : Ordinal.{u}) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finDegSum_succ, lexMul_def, ← Ordinal.opow_natCast, ← Ordinal.opow_natCast]
    refine Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 _) ?_
      (Nat.cast_lt.mpr (Nat.lt_succ_self (n + 1)))
    rwa [Ordinal.opow_natCast]
/-- Every `finDegSum c n` has finite degree. -/
theorem hasFiniteDeg_finDegSum (c : ℕ → ℕ) (n : ℕ) : HasFiniteDeg (finDegSum.{u} c n) :=
  hasFiniteDeg_iff_exists_lt_omega0_pow_nat.mpr ⟨n + 1, finDegSum_lt_omega0_pow_succ c n⟩

private lemma cnfCoeff_finDegSum_succ (c : ℕ → ℕ) (n : ℕ) :
    Ordinal.cnfCoeff (finDegSum.{u} c (n + 1)) = Finsupp.single ((n + 1 : ℕ) : Ordinal.{u})
      (c (n + 1)) + Ordinal.cnfCoeff (finDegSum.{u} c n) := by
  have hlt : finDegSum c n < (Ordinal.omega0 : Ordinal.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
    Ordinal.opow_natCast Ordinal.omega0 (n + 1) ▸ finDegSum_lt_omega0_pow_succ c n
  rw [finDegSum_succ, lexMul_def, ← Ordinal.opow_natCast]
  nth_rw 1 [← Ordinal.cnfEval_cnfCoeff (finDegSum c n)]
  rw [← Ordinal.cnfEval_single_add'
    (fun _ hc' ↦ Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hlt hc'), Ordinal.cnfCoeff_cnfEval]

/-- Outside `{0, ..., n}`, every Cantor normal form coefficient of `finDegSum c n` vanishes. -/
theorem cnfCoeff_finDegSum_eq_zero {c : ℕ → ℕ} {n : ℕ} {e : Ordinal.{u}}
    (he : ∀ i ≤ n, e ≠ (i : Ordinal.{u})) : Ordinal.cnfCoeff (finDegSum c n) e = 0 := by
  induction n with
  | zero => simpa using Finsupp.single_eq_of_ne (he 0 le_rfl)
  | succ n ih =>
    rw [cnfCoeff_finDegSum_succ, Finsupp.add_apply, Finsupp.single_eq_of_ne (he (n + 1) le_rfl),
      ih (fun i hi ↦ he i (Nat.le_succ_of_le hi)), zero_add]

/-- For `i ≤ n`, the `i`-th Cantor normal form coefficient of `finDegSum c n` equals `c i`. -/
theorem cnfCoeff_finDegSum_natCast {c : ℕ → ℕ} {n i : ℕ} (hi : i ≤ n) :
    Ordinal.cnfCoeff (finDegSum c n) (i : Ordinal.{u}) = c i := by
  induction n with
  | zero => simp [Nat.le_zero.mp hi]
  | succ n ih =>
    rw [cnfCoeff_finDegSum_succ, Finsupp.add_apply]
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · rw [Finsupp.single_eq_of_ne (Nat.cast_injective.ne hlt.ne), zero_add,
        ih (Nat.lt_succ_iff.mp hlt)]
    · rw [Finsupp.single_eq_same, cnfCoeff_finDegSum_eq_zero
        (fun j hj heq ↦ (Nat.lt_succ_of_le hj).ne' (Nat.cast_injective heq)), add_zero]

/-- Polynomial Cantor normal form expansion of any finite-degree ordinal `α`. -/
theorem eq_finDegSum_of_hasFiniteDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    α = finDegSum (fun i ↦ Ordinal.cnfCoeff α (i : Ordinal.{u})) (finOrdDeg α) := by
  rw [← Ordinal.cnfCoeff_inj]; ext e
  by_cases he : ∃ i ≤ finOrdDeg α, e = (i : Ordinal.{u})
  · rcases he with ⟨i, hi, rfl⟩; rw [cnfCoeff_finDegSum_natCast hi]
  · rw [cnfCoeff_finDegSum_eq_zero (fun i hi h ↦ he ⟨i, hi, h⟩)]
    by_cases hmem : e ∈ (Ordinal.cnfCoeff α).support
    · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hasFiniteDeg_iff_mem_support_lt_omega0.mp hα e hmem)
      exact False.elim (he ⟨j, Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow (lt_omega0_pow_finOrdDeg_succ hα) hmem)), rfl⟩)
    · exact Finsupp.notMem_support_iff.mp hmem

/-- For positive `α` of finite degree, `Ordinal.cnfCoeff α (finOrdDeg α)` is strictly positive. -/
theorem cnfCoeff_finOrdDeg_pos {α : Ordinal.{u}} (hpos : 0 < α) (hα : HasFiniteDeg α) :
    0 < Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) := by
  by_contra hle; rw [Nat.not_lt, Nat.le_zero] at hle
  have hlt : α < (Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α : Ordinal.{u}) := by
    rw [Ordinal.lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt]; intro e he
    have he' : e < (finOrdDeg α : Ordinal.{u}) + 1 := by
      simpa [Nat.cast_add_one] using
        Ordinal.mem_support_cnfCoeff_lt_of_lt_opow (lt_omega0_pow_finOrdDeg_succ hα) he
    exact lt_of_le_of_ne (Order.lt_add_one_iff.mp he')
      (fun heq ↦ Finsupp.mem_support_iff.mp he (heq ▸ hle))
  rw [← ordDeg_eq_natCast_finOrdDeg hα, ordDeg_def] at hlt
  exact hlt.not_ge (Ordinal.opow_log_le_self Ordinal.omega0 hpos.ne')

/-- Finite-degree ordinals are closed under ordinal addition. -/
theorem hasFiniteDeg_add {α β : Ordinal.{u}} (hα : HasFiniteDeg α) (hβ : HasFiniteDeg β) :
    HasFiniteDeg (α + β) := Ordinal.isPrincipal_add_omega0_opow Ordinal.omega0 hα hβ
/-- Finite-degree ordinals are closed under lexicographic multiplication. -/
theorem hasFiniteDeg_lexMul {α β : Ordinal.{u}} (hα : HasFiniteDeg α) (hβ : HasFiniteDeg β) :
    HasFiniteDeg (lexMul α β) := by
  obtain ⟨m, hm⟩ := hasFiniteDeg_iff_exists_lt_omega0_pow_nat.mp hα
  obtain ⟨n, hn⟩ := hasFiniteDeg_iff_exists_lt_omega0_pow_nat.mp hβ
  refine hasFiniteDeg_iff_exists_lt_omega0_pow_nat.mpr ⟨n + m, ?_⟩
  rw [lexMul_def, ← Ordinal.opow_natCast, Nat.cast_add, Ordinal.opow_add,
    Ordinal.opow_natCast, Ordinal.opow_natCast]
  exact (mul_le_mul_left hn.le α).trans_lt
    (mul_lt_mul_of_pos_left hm (Ordinal.opow_natCast _ _ ▸ Ordinal.opow_pos _ Ordinal.omega0_pos))

end DegreeAndFiniteDegree

section OmegaPowersAndAbsorption

private lemma omega0_pow_succ_eq_lexMul_omega0 (n : ℕ) :
    (Ordinal.omega0 : Ordinal.{u}) ^ (n + 1 : ℕ) = lexMul (Ordinal.omega0 ^ n) Ordinal.omega0 := by
  rw [show n + 1 = 1 + n from Nat.add_comm n 1, ← Ordinal.opow_natCast, Nat.cast_add,
    Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, Ordinal.opow_natCast, ← lexMul_def]

/-- `condenseOrd (ω ^ (n + 1)) = ω ^ n`. -/
theorem condenseOrd_omega0_pow_succ (n : ℕ) :
    condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ (n + 1 : ℕ)) = Ordinal.omega0 ^ n := by
  rw [omega0_pow_succ_eq_lexMul_omega0, ← timesFOrd_def, timesFOrd_omega0_right]
/-- `phiLeft oneRON (ω ^ (n + 1)) = ω ^ n`. -/
theorem phiLeft_oneRON_omega0_pow_succ (n : ℕ) :
    phiLeft oneRON ((Ordinal.omega0 : Ordinal.{u}) ^ (n + 1 : ℕ)) = Ordinal.omega0 ^ n := by
  rw [phiLeft_oneRON, condenseOrd_omega0_pow_succ]

/-- Initial decomposition: `ω ^ n = lexMul ω (ω ^ m) + D`. -/
theorem omega0_pow_eq_lexMul_omega0_add {m n : ℕ} (hmn : m < n) : ∃ D : Ordinal.{u},
    (Ordinal.omega0 : Ordinal.{u}) ^ n =
      lexMul Ordinal.omega0 ((Ordinal.omega0 : Ordinal.{u}) ^ m) + D :=
  ⟨_, (Ordinal.add_sub_cancel_of_le (by
    rw [lexMul_def, ← pow_succ, ← Ordinal.opow_natCast, ← Ordinal.opow_natCast]
    exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr hmn))).symm⟩
/-- Order-isomorphism form of `\label{how powers of omega begin}`. -/
theorem omega0_pow_orderIso_lexMul_omega0_add {m n : ℕ} (hmn : m < n) :
    ∃ D : Ordinal.{u}, (Ordinal.omega0 : Ordinal.{u}) ^ n =
        lexMul Ordinal.omega0 ((Ordinal.omega0 : Ordinal.{u}) ^ m) + D ∧
      Nonempty (((Ordinal.omega0 : Ordinal.{u}) ^ n).ToType ≃o
        (ULift.{u} ℕ ×ₗ ((Ordinal.omega0 : Ordinal.{u}) ^ m).ToType) ⊕ₗ D.ToType) := by
  obtain ⟨D, hD⟩ := omega0_pow_eq_lexMul_omega0_add hmn; refine ⟨D, hD, ?_⟩
  have heq : ordToOrderType ((Ordinal.omega0 : Ordinal.{u}) ^ n) = OrderType.type
      ((ULift.{u} ℕ ×ₗ ((Ordinal.omega0 : Ordinal.{u}) ^ m).ToType) ⊕ₗ D.ToType) := by
    rw [hD, ordToOrderType_add, ordToOrderType_lexMul, ordToOrderType_omega0,
      orderTypeOmega0_eq_type_ulift, ordToOrderType_def, ordToOrderType_def,
      orderTypeLexMul_type, ← OrderType.type_lex_sum]
  rwa [ordToOrderType_def, OrderType.type_eq_type] at heq

/-- Absorption of smaller powers of `ω`. -/
theorem omega0_pow_add_omega0_pow_of_lt {m n : ℕ} (hmn : m < n) :
    (Ordinal.omega0 : Ordinal.{u}) ^ m + Ordinal.omega0 ^ n = Ordinal.omega0 ^ n := by
  obtain ⟨D, hD⟩ := omega0_pow_eq_lexMul_omega0_add hmn; rw [hD, ← add_assoc]
  nth_rw 1 [← lexMul_one_left ((Ordinal.omega0 : Ordinal.{u}) ^ m)]
  rw [← add_lexMul, Ordinal.one_add_omega0]
/-- Absorption of any ordinal `α < ω ^ n` before `lexMul b (ω ^ n)` when `b ≠ 0`. -/
theorem add_lexMul_omega0_pow_of_lt_opow {α : Ordinal.{u}} {n b : ℕ}
    (hα : α < (Ordinal.omega0 : Ordinal.{u}) ^ n) (hb : b ≠ 0) :
    α + lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ n) =
      lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [show k.succ = 1 + k from Nat.add_comm k 1, Nat.cast_add, Nat.cast_one, add_lexMul,
    lexMul_one_left, ← add_assoc, ← Ordinal.opow_natCast,
    Ordinal.add_omega0_opow (by simpa using hα), Ordinal.opow_natCast]
/-- Absorption of finitely many lower powers of `ω` before higher ones. -/
theorem lexMul_omega0_pow_add_of_lt {m n a b : ℕ} (hmn : m < n) (hb : b ≠ 0) :
    lexMul (a : Ordinal.{u}) (Ordinal.omega0 ^ m) + lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ n) =
      lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ n) := by
  refine add_lexMul_omega0_pow_of_lt_opow ?_ hb
  rw [lexMul_def, ← Ordinal.opow_natCast, ← Ordinal.opow_natCast]
  exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 a) (Nat.cast_lt.mpr hmn)

private lemma exists_leading_add_tail_of_hasFiniteDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    ∃ T : Ordinal.{u}, T < (Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α ∧
      α = lexMul (Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : Ordinal.{u})
        (Ordinal.omega0 ^ finOrdDeg α) + T := by
  have hαeq := eq_finDegSum_of_hasFiniteDeg hα
  cases hdeg : finOrdDeg α with
  | zero => exact ⟨0, by simp, by simpa [hdeg] using hαeq⟩
  | succ m =>
    refine ⟨finDegSum (fun i ↦ Ordinal.cnfCoeff α (i : Ordinal.{u})) m,
      finDegSum_lt_omega0_pow_succ _ m, ?_⟩
    conv_lhs => rw [hαeq, hdeg, finDegSum_succ]

/-- Explicit remainder identity for `\label{k alpha is an initial segment}`:
`lexMul ((k + 1) * a_n) (ω ^ n) = lexMul k α + lexMul a_n (ω ^ n)`. -/
theorem lexMul_natCast_initial_segment_eq {α : Ordinal.{u}} (hα : HasFiniteDeg α) (k : ℕ) :
    lexMul (((k + 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
      (Ordinal.omega0 ^ finOrdDeg α) = lexMul (k : Ordinal.{u}) α + lexMul
        (Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : Ordinal.{u})
        (Ordinal.omega0 ^ finOrdDeg α) := by
  rcases eq_zero_or_pos α with rfl | hpos
  · simp
  · obtain ⟨T, hTlt, hαT⟩ := exists_leading_add_tail_of_hasFiniteDeg hα
    let lead := lexMul (Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : Ordinal.{u})
      (Ordinal.omega0 ^ finOrdDeg α)
    have habs : T + lead = lead :=
      add_lexMul_omega0_pow_of_lt_opow hTlt (cnfCoeff_finOrdDeg_pos hpos hα).ne'
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Nat.succ_mul, Nat.cast_add, add_lexMul, ih]
      change lexMul (k : Ordinal.{u}) α + lead + lead =
        lexMul ((k + 1 : ℕ) : Ordinal.{u}) α + lead
      rw [add_assoc]; nth_rw 2 [← habs]
      rw [← add_assoc lead T lead, ← hαT, ← add_assoc, ← lexMul_natCast_succ]
/-- Initial-segment decomposition: `lexMul k α` is an
initial segment of `lexMul ((k + 1) * a_n) (ω ^ n)`. -/
theorem lexMul_natCast_initial_segment {α : Ordinal.{u}} (hα : HasFiniteDeg α) (k : ℕ) :
    ∃ R : Ordinal.{u},
      lexMul (((k + 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        (Ordinal.omega0 ^ finOrdDeg α) = lexMul (k : Ordinal.{u}) α + R :=
  ⟨_, lexMul_natCast_initial_segment_eq hα k⟩
/-- Inequality form of `\label{k alpha is an initial segment}`:
`lexMul k α ≤ lexMul ((k + 1) * a_n) (ω ^ n)`. -/
theorem lexMul_natCast_le_of_hasFiniteDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α) (k : ℕ) :
    lexMul (k : Ordinal.{u}) α ≤
      lexMul (((k + 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        (Ordinal.omega0 ^ finOrdDeg α) := by
  rw [lexMul_natCast_initial_segment_eq hα k]; exact le_self_add

end OmegaPowersAndAbsorption

section PhiLeftOmegaAction

/-- For positive finite-degree `α`, `lexMul ω α = ω ^ (finOrdDeg α + 1)`. -/
theorem lexMul_omega0_eq_of_hasFiniteDeg {α : Ordinal.{u}} (hpos : 0 < α) (hα : HasFiniteDeg α) :
    lexMul Ordinal.omega0 α = (Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [lexMul_def, Ordinal.mul_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    intro b hb; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb; rw [← lexMul_def]
    refine (lexMul_natCast_le_of_hasFiniteDeg hα k).trans ?_
    rw [lexMul_def, pow_succ]; exact mul_le_mul_right (Ordinal.natCast_lt_omega0 _).le _
  · have hpow : (Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α ≤ α := by
      rw [← Ordinal.opow_natCast, ← ordDeg_eq_natCast_finOrdDeg hα]
      exact Ordinal.opow_log_le_self Ordinal.omega0 hpos.ne'
    rw [pow_succ, ← lexMul_def]; exact lexMul_le_lexMul_right Ordinal.omega0 hpow
/-- For positive finite-degree `α`, `phiLeft omegaRON α = ω ^ finOrdDeg α`. -/
theorem phiLeft_omegaRON_of_hasFiniteDeg {α : Ordinal.{u}} (hpos : 0 < α) (hα : HasFiniteDeg α) :
    phiLeft omegaRON α = (Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α := by
  rw [phiLeft_omegaRON, timesFOrd_def, lexMul_omega0_eq_of_hasFiniteDeg hpos hα,
    condenseOrd_omega0_pow_succ]
/-- Degree form of `\label{left mult by omega mod fin on ordinals of finite VD-rank}`:
`phiLeft omegaRON α = ω ^ ordDeg α` for positive finite-degree `α`. -/
theorem phiLeft_omegaRON_eq_omega0_pow_ordDeg {α : Ordinal.{u}} (hpos : 0 < α)
    (hα : HasFiniteDeg α) : phiLeft omegaRON α = (Ordinal.omega0 : Ordinal.{u}) ^ ordDeg α := by
  rw [phiLeft_omegaRON_of_hasFiniteDeg hpos hα, ordDeg_eq_natCast_finOrdDeg hα,
    Ordinal.opow_natCast]
/-- Sharpness check for `0 < α`: `phiLeft omegaRON 0 = 0`. -/
theorem phiLeft_omegaRON_zero : phiLeft omegaRON (0 : Ordinal.{u}) = 0 := by simp

end PhiLeftOmegaAction

section FiniteCondensationOnFiniteDeg

/-- Finite condensation distributes over `α + β` whenever `α` is a limit ordinal. -/
theorem condenseOrd_add_of_isSuccLimit {α β : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    condenseOrd (α + β) = condenseOrd α + condenseOrd β := by
  have hnotTop : ¬ ∃ a : α.ToType, IsTop a := fun ⟨a, ha⟩ ↦ by
    have : NoMaxOrder α.ToType :=
      Ordinal.isSuccPrelimit_type_lt_iff.mp ((Ordinal.type_toType α).symm ▸ hα.isSuccPrelimit)
    let ⟨b, hb⟩ := exists_gt a; exact (ha b).not_gt hb
  obtain ⟨e⟩ := finiteCondensationQuot_sumLex_orderIso_of_not_isTop (A := α.ToType)
    (B := β.ToType) hnotTop
  apply ordToOrderType_injective
  rw [ordToOrderType_condenseOrd, ordToOrderType_add, ordToOrderType_add,
    ordToOrderType_condenseOrd, ordToOrderType_condenseOrd, ordToOrderType_def,
    ordToOrderType_def, ← OrderType.type_lex_sum, orderTypeCondense_type,
    orderTypeCondense_type, orderTypeCondense_type, ← OrderType.type_lex_sum]
  exact OrderType.type_congr e
private lemma isSuccLimit_lexMul_natCast_omega0_opow {b : ℕ} {e : Ordinal.{u}}
    (hb : 0 < b) (he : e ≠ 0) :
    Order.IsSuccLimit (lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ e)) := by
  rw [lexMul_def]
  exact Ordinal.isSuccLimit_mul_left (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he)
    (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr hb)

/-- `condenseOrd (lexMul b (ω ^ (m + 1))) = lexMul b (ω ^ m)` for `b m : ℕ`. -/
theorem condenseOrd_lexMul_natCast_omega0_pow_succ (b m : ℕ) :
    condenseOrd (lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ (m + 1 : ℕ))) =
      lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ m) := by
  rw [omega0_pow_succ_eq_lexMul_omega0, ← lexMul_assoc, ← timesFOrd_def, timesFOrd_omega0_right]
private lemma condenseOrd_lexMul_omega0_pow_succ_add (b m : ℕ) (β : Ordinal.{u}) :
    condenseOrd (lexMul (b : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ (m + 1 : ℕ)) + β) =
      lexMul (b : Ordinal.{u}) (Ordinal.omega0 ^ m) + condenseOrd β := by
  cases b with
  | zero => simp
  | succ k =>
    rw [condenseOrd_add_of_isSuccLimit (by
      rw [← Ordinal.opow_natCast]
      exact isSuccLimit_lexMul_natCast_omega0_opow (Nat.succ_pos k)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))), condenseOrd_lexMul_natCast_omega0_pow_succ]

/-- Distribution of finite condensation over Cantor normal form sums. -/
theorem condenseOrd_cnfListEval {l : List (Ordinal.{u} × ℕ)} (hl : IsValidCNFList l) :
    condenseOrd (cnfListEval l) =
      (l.map fun p ↦ condenseOrd (lexMul (p.2 : Ordinal.{u}) (Ordinal.omega0 ^ p.1))).sum := by
  induction l with
  | nil => simp
  | cons p t ih =>
    cases t with
    | nil => simp
    | cons q t' =>
      have hp1 : p.1 ≠ 0 :=
        ((zero_le : (0 : Ordinal.{u}) ≤ q.1).trans_lt (hl.fst_lt_of_mem List.mem_cons_self)).ne'
      rw [cnfListEval_cons, condenseOrd_add_of_isSuccLimit
        (isSuccLimit_lexMul_natCast_omega0_opow (isValidCNFList_cons.mp hl).1 hp1),
        ih (isValidCNFList_tail hl)]
      simp only [List.map_cons, List.sum_cons]

/-- `condenseOrd` on finite ordinals `(k : Ordinal.{u})` sends `0 ↦ 0` and positive `k ↦ 1`. -/
theorem condenseOrd_natCast (k : ℕ) :
    condenseOrd (k : Ordinal.{u}) = if k = 0 then 0 else 1 := by
  cases k with | zero => simp | succ m => simp
/-- `phiLeft oneRON` on finite ordinals `(k : Ordinal.{u})` sends `0 ↦ 0` and positive `k ↦ 1`. -/
theorem phiLeft_oneRON_natCast (k : ℕ) :
    phiLeft oneRON (k : Ordinal.{u}) = if k = 0 then 0 else 1 := by
  rw [phiLeft_oneRON, condenseOrd_natCast]

/-- Explicit derivative formula on any `finDegSum c (m + 1)`. -/
theorem condenseOrd_finDegSum_succ (c : ℕ → ℕ) (m : ℕ) :
    condenseOrd (finDegSum.{u} c (m + 1)) =
      finDegSum.{u} (fun j ↦ c (j + 1)) m + (if c 0 = 0 then 0 else 1) := by
  induction m with
  | zero => rw [finDegSum_succ, finDegSum_zero, finDegSum_zero,
      condenseOrd_lexMul_omega0_pow_succ_add, pow_zero, lexMul_one_right, condenseOrd_natCast]
  | succ k ih => rw [finDegSum_succ, condenseOrd_lexMul_omega0_pow_succ_add, ih, ← add_assoc,
      ← finDegSum_succ (fun j ↦ c (j + 1)) k]

/-- Effect of `condenseOrd` on positive-degree finite-degree ordinals. -/
theorem condenseOrd_of_hasFiniteDeg_pos {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 0 < finOrdDeg α) : condenseOrd α =
      finDegSum (fun i ↦ Ordinal.cnfCoeff α (i + 1 : ℕ)) (finOrdDeg α - 1) +
        (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg.ne'
  conv_lhs => rw [eq_finDegSum_of_hasFiniteDeg hα, hm]
  rw [Nat.succ_eq_add_one] at hm ⊢
  rw [condenseOrd_finDegSum_succ, hm, Nat.add_sub_cancel]; rfl
/-- Effect of `phiLeft oneRON` on positive-degree finite-degree ordinals. -/
theorem phiLeft_oneRON_of_hasFiniteDeg_pos {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 0 < finOrdDeg α) : phiLeft oneRON α =
      finDegSum (fun i ↦ Ordinal.cnfCoeff α (i + 1 : ℕ)) (finOrdDeg α - 1) +
        (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1) := by
  rw [phiLeft_oneRON, condenseOrd_of_hasFiniteDeg_pos hα hdeg]

private lemma finDegSum_add_natCast (b : ℕ → ℕ) (m k : ℕ) :
    finDegSum.{u} b m + (k : Ordinal.{u}) =
      finDegSum.{u} (fun j ↦ if j = 0 then b 0 + k else b j) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finDegSum_succ, add_assoc, ih,
      finDegSum_succ (fun j ↦ if j = 0 then b 0 + k else b j) m]; simp
/-- Single `finDegSum` form of `condenseOrd α` for positive finite degree `α`. -/
theorem condenseOrd_of_hasFiniteDeg_pos_finDegSum {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 0 < finOrdDeg α) : condenseOrd α = finDegSum (fun j ↦
      if j = 0 then Ordinal.cnfCoeff α 1 + (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1)
      else Ordinal.cnfCoeff α (j + 1 : ℕ)) (finOrdDeg α - 1) := by
  rw [condenseOrd_of_hasFiniteDeg_pos hα hdeg]
  have hcast : ((if Ordinal.cnfCoeff α 0 = 0 then (0 : ℕ) else 1 : ℕ) : Ordinal.{u}) =
      if Ordinal.cnfCoeff α 0 = 0 then 0 else 1 := by split_ifs <;> simp
  rw [← hcast, finDegSum_add_natCast]
  exact congrArg (fun f ↦ finDegSum f (finOrdDeg α - 1)) (funext fun j ↦ by cases j <;> simp)

private lemma cnfCoeff_of_hasFiniteDeg_gt_finOrdDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    {k : ℕ} (hk : finOrdDeg α < k) : Ordinal.cnfCoeff α (k : Ordinal.{u}) = 0 := by
  by_contra hne
  exact hk.not_ge (Nat.le_of_lt_succ (Nat.cast_lt.mp (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow
    (lt_omega0_pow_finOrdDeg_succ hα) (Finsupp.mem_support_iff.mpr hne))))
private lemma eq_cnfCoeff_zero_of_finOrdDeg_eq_zero {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : finOrdDeg α = 0) : α = (Ordinal.cnfCoeff α 0 : Ordinal.{u}) := by
  simpa [hdeg] using eq_finDegSum_of_hasFiniteDeg hα

/-- Constant CNF coefficient of `condenseOrd α`: `a_1 + c_α`. -/
theorem cnfCoeff_condenseOrd_zero {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    Ordinal.cnfCoeff (condenseOrd α) 0 =
      Ordinal.cnfCoeff α 1 + (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1) := by
  by_cases hdeg : 0 < finOrdDeg α
  · rw [condenseOrd_of_hasFiniteDeg_pos_finDegSum hα hdeg]
    simpa using cnfCoeff_finDegSum_natCast (c := fun j ↦
      if j = 0 then Ordinal.cnfCoeff α 1 + (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1)
      else Ordinal.cnfCoeff α (j + 1 : ℕ)) (Nat.zero_le (finOrdDeg α - 1))
  · rw [Nat.not_lt, Nat.le_zero] at hdeg
    rw [show Ordinal.cnfCoeff α 1 = 0 by
      simpa using cnfCoeff_of_hasFiniteDeg_gt_finOrdDeg hα (k := 1) (by omega), zero_add]
    conv_lhs => rw [eq_cnfCoeff_zero_of_finOrdDeg_eq_zero hα hdeg, condenseOrd_natCast]
    by_cases hc0 : Ordinal.cnfCoeff α 0 = 0 <;> simp [hc0]
/-- Higher CNF coefficients (`j ≥ 1`) of `condenseOrd α` shift downward by `1`. -/
theorem cnfCoeff_condenseOrd_succ {α : Ordinal.{u}} (hα : HasFiniteDeg α) {j : ℕ} (hj : 1 ≤ j) :
    Ordinal.cnfCoeff (condenseOrd α) (j : Ordinal.{u}) =
      Ordinal.cnfCoeff α ((j + 1 : ℕ) : Ordinal.{u}) := by
  by_cases hdeg : 0 < finOrdDeg α
  · rw [condenseOrd_of_hasFiniteDeg_pos_finDegSum hα hdeg]
    by_cases hjm : j ≤ finOrdDeg α - 1
    · rw [cnfCoeff_finDegSum_natCast hjm]; simp [Nat.one_le_iff_ne_zero.mp hj]
    · rw [cnfCoeff_finDegSum_eq_zero]
      · exact (cnfCoeff_of_hasFiniteDeg_gt_finOrdDeg hα (by omega)).symm
      · intro i hi heq; exact hjm (Nat.cast_injective heq ▸ hi)
  · rw [Nat.not_lt, Nat.le_zero] at hdeg
    rw [cnfCoeff_of_hasFiniteDeg_gt_finOrdDeg hα (by omega)]
    conv_lhs => rw [eq_cnfCoeff_zero_of_finOrdDeg_eq_zero hα hdeg, condenseOrd_natCast]
    split_ifs <;> simp [Finsupp.single_eq_of_ne (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj))]
/-- Every CNF coefficient of `condenseOrd α` at `e ≥ ω` vanishes for finite-degree `α`. -/
theorem cnfCoeff_condenseOrd_of_omega0_le {α e : Ordinal.{u}} (hα : HasFiniteDeg α)
    (he : Ordinal.omega0 ≤ e) : Ordinal.cnfCoeff (condenseOrd α) e = 0 := by
  by_contra hne
  exact (hasFiniteDeg_iff_mem_support_lt_omega0.mp
    (hasFiniteDeg_of_le (condenseOrd_le_self α) hα) e (Finsupp.mem_support_iff.mpr hne)).not_ge he

/-- Closure of `HasFiniteDeg` under `condenseOrd`. -/
theorem HasFiniteDeg.condenseOrd {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    HasFiniteDeg (condenseOrd α) := hasFiniteDeg_of_le (condenseOrd_le_self α) hα
/-- Closure of `HasFiniteDeg` under `phiLeft x` for every `x : BasisRON`. -/
theorem HasFiniteDeg.phiLeft {α : Ordinal.{u}} (hα : HasFiniteDeg α) (x : BasisRON.{u}) :
    HasFiniteDeg (phiLeft x α) := by
  rcases BasisRON.eq_cases x with rfl | rfl
  · rw [phiLeft_oneRON]; exact hα.condenseOrd
  · rcases eq_zero_or_pos α with rfl | hpos
    · rw [phiLeft_omegaRON_zero]; exact hasFiniteDeg_zero
    · rw [phiLeft_omegaRON_of_hasFiniteDeg hpos hα]; exact hasFiniteDeg_omega0_pow (finOrdDeg α)

private lemma omega0_pow_le_finDegSum {c : ℕ → ℕ} {m : ℕ} (hc : 0 < c m) :
    (Ordinal.omega0 : Ordinal.{u}) ^ m ≤ finDegSum c m := by
  cases m with
  | zero => rw [pow_zero, finDegSum_zero]; exact Nat.one_le_cast.mpr hc
  | succ k =>
    rw [finDegSum_succ, lexMul_def]
    exact (Ordinal.le_mul_left _ (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr hc)).trans
      le_self_add
private lemma finOrdDeg_finDegSum_of_pos {c : ℕ → ℕ} {m : ℕ} (hc : 0 < c m) :
    finOrdDeg (finDegSum.{u} c m) = m := by
  have hle : (Ordinal.omega0 : Ordinal.{u}) ^ (m : Ordinal.{u}) ≤ finDegSum c m :=
    Ordinal.opow_natCast Ordinal.omega0 m ▸ omega0_pow_le_finDegSum hc
  have hlt : finDegSum.{u} c m < (Ordinal.omega0 : Ordinal.{u}) ^ ((m : Ordinal.{u}) + 1) := by
    rw [← Nat.cast_add_one, Ordinal.opow_natCast]; exact finDegSum_lt_omega0_pow_succ c m
  rw [finOrdDeg_def, ordDeg_def, (Ordinal.log_eq_iff Ordinal.one_lt_omega0
    ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le hle).ne' (m : Ordinal.{u})).mpr
    ⟨hle, hlt⟩, Ordinal.card_nat, Cardinal.toNat_natCast]

/-- Degree drop under `condenseOrd` for positive finite degree. -/
theorem finOrdDeg_condenseOrd_of_pos {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 0 < finOrdDeg α) : finOrdDeg (condenseOrd α) = finOrdDeg α - 1 := by
  have hpos : 0 < α := by by_contra h; simp [nonpos_iff_eq_zero.mp (not_lt.mp h)] at hdeg
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg.ne'; rw [Nat.succ_eq_add_one] at hm
  rw [condenseOrd_of_hasFiniteDeg_pos_finDegSum hα hdeg, hm, Nat.add_sub_cancel]
  refine finOrdDeg_finDegSum_of_pos ?_
  cases m with
  | zero => exact Nat.add_pos_left (by simpa [hm] using cnfCoeff_finOrdDeg_pos hpos hα) _
  | succ k => simpa [hm] using cnfCoeff_finOrdDeg_pos hpos hα
/-- `ordDeg` drop under `condenseOrd` for positive finite degree. -/
theorem ordDeg_condenseOrd_of_pos {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 0 < finOrdDeg α) :
    ordDeg (condenseOrd α) = ((finOrdDeg α - 1 : ℕ) : Ordinal.{u}) := by
  rw [ordDeg_eq_natCast_finOrdDeg hα.condenseOrd, finOrdDeg_condenseOrd_of_pos hα hdeg]

end FiniteCondensationOnFiniteDeg

end Papers.arxiv_2505_01936
