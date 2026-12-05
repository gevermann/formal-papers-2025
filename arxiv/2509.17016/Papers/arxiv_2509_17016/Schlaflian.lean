module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_17016.Guardian
public import Papers.arxiv_2509_17016.LieDifferentiation

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Upper and Lower Schläflian Matrices and the Power-Transformation Representation

Formalization of $s_p(z)$, $U_p(A)$, and $L_p(A)$ from Section III of Bar-Shalom, Ovseevich,
and Margaliot (`arXiv:2509.17016`), including the Schur spectral theorem for $L_p(A)$ and
`Proposition \ref{prop:lower}` ($A \mapsto L_2(A)$).

## Main declarations

* `MonoTuple`, `card_monoTuple`, `monoTupleOrderIsoFin`, `monoExpCount`, `monoTuplePair`,
  `card_two_two`: lexicographical monotone $p$-tuples in `Fin n` and dimension $\binom{n+p-1}{p}$.
* `monoLiftIdx`, `monoLiftRing`, `monoLift`, `monoLift_one`, `monoLift_fin_two_two`:
  monomial lift $s_p(z)$ over commutative rings and $\mathbb{R}$.
* `sameHistogram`, `upperSchlaflianIdx`, `upperSchlaflian`, `monoLiftRing_mulVec`,
  `eq_upperSchlaflian_of_monoLift_mulVec`, `upperSchlaflian_one`, `upperSchlaflian_mul`,
  `upperSchlaflian_fin_two_two`, `upperSchlaflian_diagonal`,
  `upperSchlaflianIdx_isUpperTriangular`: upper Schläflian $U_p(A)$ and $s_p(Az) = U_p(A)s_p(z)$.
* `lowerSchlaflianIdx`, `lowerSchlaflian`, `lowerSchlaflianLinearMap`,
  `hasDerivAt_upperSchlaflian_one_add`, `hasDerivAt_upperSchlaflian_exp`,
  `hasDerivAt_monoLift_of_ode`, `eq_lowerSchlaflian_of_ode`, `lowerSchlaflian_fin_two_two`,
  `lowerSchlaflianIdx_two_entry_pair`, `lowerSchlaflianIdx_two_mulVec_symm`,
  `lowerSchlaflian_conj`, `lowerSchlaflianIdx_isUpperTriangular`,
  `charpoly_lowerSchlaflian_real_eq_prod`, `roots_charpoly_lowerSchlaflian_real`,
  `aeval_charpoly_lowerSchlaflian_eq_zero_iff`: lower Schläflian $L_p(A)$ and spectrum.
* `upperSchlaflianGroupRep`, `lieRepOfGroupRep_upperSchlaflianGroupRep`,
  `lowerSchlaflian_isLieAlgebraRep`, `det_lowerSchlaflian_two_isStrongGuardianMap`,
  `lowerSchlaflian_two_isGuardianRep`: `Proposition \ref{prop:lower}`.

## Source correspondence & errata

Corresponds to `main.tex`, Section III (`sec:previous`,
lines 1034–1196): `\eqref{eq:pmat}`, `\eqref{eq:prot}`, `\eqref{eq:nedfork}`, `\eqref{eq:deflow}`,
`\eqref{eq:las2}`, and `Proposition \ref{prop:lower}`. Erratum (`arXiv:2509.17016v1`, lines 1040,
1084, 1149): exponent bound written $p_i \in \{0,\dots,n\}$ instead of $p_i \le p$
(`monoExpCount_le`) when $p > n$.
-/

public section

namespace Papers.arxiv_2509_17016

open Filter Polynomial Topology
open scoped Matrix

/-! ### 1. Lexicographical monotone p-tuples and the monomial lift -/

section MonoTuple

/-- A nondecreasing `p`-tuple of indices in `Fin n`, indexing monomials of degree `p`. -/
@[ext] structure MonoTuple (n p : ℕ) where
  /-- The underlying monotone function `Fin p → Fin n`. -/
  toFun : Fin p → Fin n
  /-- Monotonicity (`a ≤ b → toFun a ≤ toFun b`). -/
  monotone' : Monotone toFun

instance (n p : ℕ) : CoeFun (MonoTuple n p) (fun _ ↦ Fin p → Fin n) := ⟨MonoTuple.toFun⟩

/-- Coercing a `MonoTuple` constructed from `f` yields `f`. -/
@[simp] theorem MonoTuple.coe_mk {n p : ℕ} (f : Fin p → Fin n) (hf : Monotone f) :
    ((⟨f, hf⟩ : MonoTuple n p) : Fin p → Fin n) = f := rfl

/-- Monotonicity of the underlying function of a `MonoTuple`. -/
protected theorem MonoTuple.monotone {n p : ℕ} (α : MonoTuple n p) : Monotone α := α.monotone'

/-- Equivalence between `MonoTuple n p` and `{ f : Fin p → Fin n // Monotone f }`. -/
@[expose] def monoTupleEquivSubtype (n p : ℕ) :
    MonoTuple n p ≃ { f : Fin p → Fin n // Monotone f } :=
  ⟨fun α ↦ ⟨α.toFun, α.monotone'⟩, fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (n p : ℕ) : Fintype (MonoTuple n p) :=
  Fintype.ofEquiv { f : Fin p → Fin n // Monotone f } (monoTupleEquivSubtype n p).symm

instance (n p : ℕ) : LinearOrder (MonoTuple n p) :=
  LinearOrder.lift' (fun α : MonoTuple n p ↦ List.ofFn α.toFun) fun _ _ h ↦
    MonoTuple.ext (List.ofFn_injective h)

/-- Strict order on `MonoTuple n p` agrees with `List.Lex (· < ·)` on `List.ofFn`. -/
theorem MonoTuple.lt_iff_lex {n p : ℕ} (α β : MonoTuple n p) :
    α < β ↔ List.Lex (· < ·) (List.ofFn α.toFun) (List.ofFn β.toFun) := Iff.rfl

private theorem list_lex_ofFn_iff_exists {n : ℕ} :
    ∀ {p : ℕ} (f g : Fin p → Fin n), List.Lex (· < ·) (List.ofFn f) (List.ofFn g) ↔
        ∃ k : Fin p, (∀ j : Fin p, j < k → f j = g j) ∧ f k < g k
  | 0, _, _ => by simp
  | _ + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ]; constructor
    · intro h; generalize ha : f 0 = a at h; generalize hb : g 0 = b at h; cases h with
      | rel h0 => exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ha ▸ hb ▸ h0⟩
      | cons ht =>
        obtain ⟨k, hke, hkl⟩ := (list_lex_ofFn_iff_exists (f ∘ Fin.succ) (g ∘ Fin.succ)).1 ht
        exact ⟨k.succ, fun j hj ↦ by cases j using Fin.cases with
          | zero => exact ha.trans hb.symm
          | succ j' => exact hke j' (Fin.succ_lt_succ_iff.1 hj), hkl⟩
    · rintro ⟨k, hke, hkl⟩; cases k using Fin.cases with
      | zero => exact List.Lex.rel hkl
      | succ k' =>
        rw [hke 0 (Fin.succ_pos k')]; exact List.Lex.cons <|
          (list_lex_ofFn_iff_exists (f ∘ Fin.succ) (g ∘ Fin.succ)).2
            ⟨k', fun j' hj' ↦ hke j'.succ (Fin.succ_lt_succ_iff.2 hj'), hkl⟩

/-- Strict lexicographical order characterization on `MonoTuple n p`. -/
theorem MonoTuple.lt_iff_exists {n p : ℕ} (α β : MonoTuple n p) :
    α < β ↔ ∃ k : Fin p, (∀ j : Fin p, j < k → α j = β j) ∧ α k < β k :=
  list_lex_ofFn_iff_exists α.toFun β.toFun

/-- Pointwise inequality implies lexicographical inequality on `MonoTuple n p`. -/
theorem MonoTuple.le_of_forall_le {n p : ℕ} {α β : MonoTuple n p}
    (h : ∀ k : Fin p, α k ≤ β k) : α ≤ β := by
  by_contra hlt; obtain ⟨k, _, hk⟩ := (MonoTuple.lt_iff_exists β α).1 (lt_of_not_ge hlt)
  exact absurd (h k) (not_le_of_gt hk)

private lemma strictMono_gap {m p : ℕ} {g : Fin p → Fin m} (hg : StrictMono g)
    (a b : Fin p) (hab : a ≤ b) : (b : ℕ) - (a : ℕ) ≤ (g b : ℕ) - (g a : ℕ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (a : ℕ) ≤ b by exact hab)
  suffices ∀ d : ℕ, ∀ b : Fin p, (b : ℕ) = (a : ℕ) + d → d ≤ (g b : ℕ) - (g a : ℕ) by
    have := this d b hd; omega
  intro d; induction d with
  | zero => intro b hb; obtain rfl : a = b := Fin.ext (by omega); simp
  | succ d ih =>
    intro b hb; let b' : Fin p := ⟨(a : ℕ) + d, by have := b.isLt; omega⟩
    have hgb := hg (by change (a : ℕ) + d < b; omega : b' < b)
    have hga : (g a : ℕ) ≤ g b' := hg.monotone (by change (a : ℕ) ≤ (a : ℕ) + d; omega)
    have ih' := ih b' rfl; omega

private lemma strictMono_sub_val_bounds {n' p : ℕ} (g : Fin p ↪o Fin (n' + p)) (k : Fin p) :
    (k : ℕ) ≤ (g k : ℕ) ∧ (g k : ℕ) - (k : ℕ) < n' + 1 := by
  have h1 := strictMono_gap g.strictMono ⟨0, k.pos⟩ k (Fin.le_def.2 (Nat.zero_le _))
  let last : Fin p := ⟨p - 1, Nat.sub_lt k.pos Nat.zero_lt_one⟩
  have h2 := strictMono_gap g.strictMono k last (by change (k : ℕ) ≤ p - 1; have := k.isLt; omega)
  have hlast : (g last : ℕ) < n' + p := (g last).isLt
  change (k : ℕ) - 0 ≤ (g k : ℕ) - (g ⟨0, k.pos⟩ : ℕ) at h1
  change p - 1 - (k : ℕ) ≤ (g last : ℕ) - (g k : ℕ) at h2; exact ⟨by omega, by omega⟩

private def monoTuplePowersetCardEquiv (n' p : ℕ) :
    MonoTuple (n' + 1) p ≃
      { s : Finset (Fin (n' + p)) // s ∈ Finset.powersetCard p Finset.univ } where
  toFun α :=
    let f : Fin p → Fin (n' + p) := fun k ↦
      ⟨(α k : ℕ) + k, by have := (α k).isLt; have := k.isLt; omega⟩
    ⟨Finset.univ.image f, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
        have hv : (α a : ℕ) + a = (α b : ℕ) + b := congrArg Fin.val hab
        rcases lt_trichotomy a b with h | rfl | h
        · have : (α a : ℕ) ≤ α b := α.monotone' h.le; have : (a : ℕ) < b := h; omega
        · rfl
        · have : (α b : ℕ) ≤ α a := α.monotone' h.le; have : (b : ℕ) < a := h; omega),
        Finset.card_univ, Fintype.card_fin]⟩⟩
  invFun s :=
    let g : Fin p ↪o Fin (n' + p) := s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2
    { toFun := fun k ↦ ⟨(g k : ℕ) - k, (strictMono_sub_val_bounds g k).2⟩
      monotone' := fun a b hab ↦ by
        have := strictMono_gap g.strictMono a b hab; have : (g a : ℕ) ≤ g b := g.monotone hab
        have := (strictMono_sub_val_bounds g a).1; have := (strictMono_sub_val_bounds g b).1
        change (g a : ℕ) - a ≤ (g b : ℕ) - b; have : (a : ℕ) ≤ b := hab; omega }
  left_inv α := by
    ext k; let f : Fin p → Fin (n' + p) := fun k ↦
      ⟨(α k : ℕ) + k, by have := (α k).isLt; have := k.isLt; omega⟩
    have hf : StrictMono f := fun a b hab ↦ by
      change (α a : ℕ) + a < (α b : ℕ) + b
      have : (α a : ℕ) ≤ α b := α.monotone' hab.le; have : (a : ℕ) < b := hab; omega
    have huniq := Finset.orderEmbOfFin_unique
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])
      (fun x ↦ Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
    change ((Finset.univ.image f).orderEmbOfFin _ k : ℕ) - k = (α k : ℕ); rw [← huniq]; simp [f]
  right_inv s := Subtype.ext <| by
    let g := s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2
    have hfun : (fun k : Fin p ↦ (⟨((⟨(g k : ℕ) - k,
        (strictMono_sub_val_bounds g k).2⟩ : Fin (n' + 1)) : ℕ) + k, by
          have := (strictMono_sub_val_bounds g k).2; have := k.isLt; omega⟩ :
          Fin (n' + p))) = g := by
      funext k; ext; have := (strictMono_sub_val_bounds g k).1; dsimp only; omega
    dsimp only; rw [hfun]; exact Finset.image_orderEmbOfFin_univ s.1 _

/-- Stars-and-bars cardinality of `MonoTuple n p`: `(n + p - 1).choose p`. -/
theorem card_monoTuple (n p : ℕ) : Fintype.card (MonoTuple n p) = (n + p - 1).choose p := by
  cases n with
  | zero => cases p with
    | zero =>
      have : Unique (MonoTuple 0 0) := ⟨⟨⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i⟩⟩,
        fun _ ↦ MonoTuple.ext (funext fun x ↦ Fin.elim0 x)⟩; simp
    | succ p' =>
      have : IsEmpty (MonoTuple 0 (p' + 1)) := ⟨fun α ↦ Fin.elim0 (α 0)⟩
      rw [Fintype.card_eq_zero, eq_comm]; exact Nat.choose_eq_zero_of_lt (by omega)
  | succ n' =>
    rw [Fintype.card_congr (monoTuplePowersetCardEquiv n' p), Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; congr 1; omega

/-- Canonical order isomorphism `MonoTuple n p ≃o Fin ((n + p - 1).choose p)`. -/
@[expose] def monoTupleOrderIsoFin (n p : ℕ) : MonoTuple n p ≃o Fin ((n + p - 1).choose p) :=
  (Fintype.orderIsoFinOfCardEq (MonoTuple n p) (card_monoTuple n p)).symm

/-- Multiplicity `p_i` of coordinate `i : Fin n` in a nondecreasing `p`-tuple `α`. -/
@[expose] def monoExpCount {n p : ℕ} (α : MonoTuple n p) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin p ↦ α k = i)).card

/-- Definitional expansion of `monoExpCount`. -/
theorem monoExpCount_def {n p : ℕ} (α : MonoTuple n p) (i : Fin n) :
    monoExpCount α i = (Finset.univ.filter (fun k : Fin p ↦ α k = i)).card := rfl

/-- The exponent multiplicities of any `α : MonoTuple n p` sum to `p`. -/
theorem sum_monoExpCount {n p : ℕ} (α : MonoTuple n p) : ∑ i : Fin n, monoExpCount α i = p := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset (Fin n))) (f := α.toFun) (fun _ _ ↦ Finset.mem_univ _)
  simpa [monoExpCount, Finset.card_univ, Fintype.card_fin] using h.symm

/-- Each exponent multiplicity satisfies `monoExpCount α i ≤ p` (note: `p`, not `n`). -/
theorem monoExpCount_le {n p : ℕ} (α : MonoTuple n p) (i : Fin n) : monoExpCount α i ≤ p :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin p)

private lemma lt_card_filter_le_iff {n p : ℕ} (α : MonoTuple n p) (k : Fin p) (i : Fin n) :
    (k : ℕ) < (Finset.univ.filter (fun k' : Fin p ↦ α k' ≤ i)).card ↔ α k ≤ i := by
  constructor
  · intro hk; by_contra hnot
    have hsub : Finset.univ.filter (fun k' : Fin p ↦ α k' ≤ i) ⊆ Finset.Iio k := fun k' hk' ↦ by
      rw [Finset.mem_Iio]; rw [Finset.mem_filter] at hk'; by_contra hle
      exact absurd (hk'.2.trans_lt (lt_of_not_ge hnot))
        (not_lt_of_ge (α.monotone' (le_of_not_gt hle)))
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k); omega
  · intro hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k' : Fin p ↦ α k' ≤ i) := fun k' hk' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (α.monotone' (Finset.mem_Iic.1 hk')).trans hk
    have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega

/-- A monotone tuple `α : MonoTuple n p` is uniquely determined by `monoExpCount α`. -/
theorem monoExpCount_injective {n p : ℕ} : Function.Injective (monoExpCount (n := n) (p := p)) := by
  have hsum : ∀ (γ : MonoTuple n p) (i : Fin n), (Finset.univ.filter (fun k : Fin p ↦ γ k ≤ i)).card
      = ∑ j ∈ Finset.Iic i, monoExpCount γ j := fun γ i ↦ by
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.Iic i) (f := γ.toFun)
      (fun k hk ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hk).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [monoExpCount]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hkj ↦ hkj ▸ Finset.mem_Iic.1 hj
  intro α β h; ext k
  have hle_iff : ∀ i : Fin n, α k ≤ i ↔ β k ≤ i := fun i ↦ by
    rw [← lt_card_filter_le_iff α k i, ← lt_card_filter_le_iff β k i, hsum, hsum]; simp only [h]
  exact le_antisymm ((hle_iff (β k)).2 le_rfl) ((hle_iff (α k)).1 le_rfl)

/-- Construct a `MonoTuple n 2` from an ordered pair `i ≤ j` in `Fin n`. -/
@[expose] def monoTuplePair {n : ℕ} {i j : Fin n} (hij : i ≤ j) : MonoTuple n 2 where
  toFun := ![i, j]; monotone' a b hab := by fin_cases a <;> fin_cases b <;> simp_all

/-- First entry of `monoTuplePair hij` is `i`. -/
@[simp, grind =] theorem monoTuplePair_zero {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    monoTuplePair hij 0 = i := rfl
/-- Second entry of `monoTuplePair hij` is `j`. -/
@[simp, grind =] theorem monoTuplePair_one {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    monoTuplePair hij 1 = j := rfl

/-- Lexicographical comparison of `monoTuplePair hij₁` and `monoTuplePair hij₂`. -/
theorem monoTuplePair_lt_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (hij₁ : i₁ ≤ j₁) (hij₂ : i₂ ≤ j₂) :
    monoTuplePair hij₁ < monoTuplePair hij₂ ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) := by
  rw [MonoTuple.lt_iff_exists, Fin.exists_fin_two]; simp

/-- Every `α : MonoTuple n 2` equals `monoTuplePair` at `(α 0, α 1)`. -/
theorem monoTuple_two_eq_pair {n : ℕ} (α : MonoTuple n 2) :
    α = monoTuplePair (α.monotone' (by decide : (0 : Fin 2) ≤ 1)) := by ext k; fin_cases k <;> rfl

/-- Equivalence between `{ p : Fin n × Fin n // p.1 ≤ p.2 }` and `MonoTuple n 2`. -/
@[expose] def monoTuplePairEquiv (n : ℕ) : { p : Fin n × Fin n // p.1 ≤ p.2 } ≃ MonoTuple n 2 :=
  ⟨fun p ↦ monoTuplePair p.2, fun α ↦ ⟨(α 0, α 1), α.monotone' (by decide : (0 : Fin 2) ≤ 1)⟩,
    fun _ ↦ by ext <;> rfl, fun α ↦ (monoTuple_two_eq_pair α).symm⟩

/-- Indexed monomial lift `s_p(z)` over `MonoTuple n p` for any commutative ring `R`. -/
@[expose] def monoLiftIdx {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R) : MonoTuple n p → R :=
  fun α ↦ ∏ k : Fin p, z (α k)

/-- Definitional expansion of `monoLiftIdx`. -/
theorem monoLiftIdx_def {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R) (α : MonoTuple n p) :
    monoLiftIdx n p z α = ∏ k : Fin p, z (α k) := rfl

/-- Product-of-powers form of `monoLiftIdx`: `∏ i, z i ^ monoExpCount α i`. -/
theorem monoLiftIdx_eq_prod_pow {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R)
    (α : MonoTuple n p) : monoLiftIdx n p z α = ∏ i : Fin n, z i ^ monoExpCount α i := by
  rw [monoLiftIdx_def, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := α.toFun)
    (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ z (α k))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_congr rfl fun k hk ↦ by
    rw [(Finset.mem_filter.1 hk).2], Finset.prod_const, monoExpCount]

/-- Monomial lift `s_p(z) : Fin ((n + p - 1).choose p) → R` over any commutative ring `R`. -/
@[expose] def monoLiftRing {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R) :
    Fin ((n + p - 1).choose p) → R := fun i ↦ monoLiftIdx n p z ((monoTupleOrderIsoFin n p).symm i)

/-- Definitional expansion of `monoLiftRing`. -/
theorem monoLiftRing_def {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R)
    (i : Fin ((n + p - 1).choose p)) :
    monoLiftRing n p z i = monoLiftIdx n p z ((monoTupleOrderIsoFin n p).symm i) := rfl
/-- Evaluation of `monoLiftRing` at `monoTupleOrderIsoFin n p α`. -/
@[simp, grind =] theorem monoLiftRing_apply {R : Type*} [CommRing R] (n p : ℕ) (z : Fin n → R)
    (α : MonoTuple n p) :
    monoLiftRing n p z (monoTupleOrderIsoFin n p α) = monoLiftIdx n p z α := by simp [monoLiftRing]

/-- Real monomial lift `s_p(z) : Fin ((n + p - 1).choose p) → ℝ`. -/
@[expose] def monoLift (n p : ℕ) (z : Fin n → ℝ) : Fin ((n + p - 1).choose p) → ℝ :=
  monoLiftRing n p z

/-- Definitional expansion of `monoLift`. -/
theorem monoLift_def (n p : ℕ) (z : Fin n → ℝ) : monoLift n p z = monoLiftRing n p z := rfl
/-- Evaluation of `monoLift` at `monoTupleOrderIsoFin n p α`. -/
@[simp, grind =] theorem monoLift_apply (n p : ℕ) (z : Fin n → ℝ) (α : MonoTuple n p) :
    monoLift n p z (monoTupleOrderIsoFin n p α) = monoLiftIdx n p z α := monoLiftRing_apply n p z α

private def monoTupleOneOrderIso (n : ℕ) : MonoTuple n 1 ≃o Fin n where
  toFun α := α 0; invFun i := ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
  left_inv α := MonoTuple.ext (funext fun k ↦ by rw [Fin.eq_zero k]); right_inv _ := rfl
  map_rel_iff' {α β} := by
    change α 0 ≤ β 0 ↔ α ≤ β
    rw [← not_lt, ← not_lt, MonoTuple.lt_iff_exists, Fin.exists_fin_one]; simp

/-- For `p = 1`, `s_1(z)` reduces to `z` modulo `finCongr`. -/
theorem monoLiftRing_one {R : Type*} [CommRing R] (n : ℕ) (z : Fin n → R)
    (i : Fin ((n + 1 - 1).choose 1)) : monoLiftRing n 1 z i = z (finCongr (by simp) i) := by
  let e : Fin ((n + 1 - 1).choose 1) ≃o Fin n :=
    (monoTupleOrderIsoFin n 1).symm.trans (monoTupleOneOrderIso n)
  rw [monoLiftRing_def, monoLiftIdx_def, Fin.prod_univ_one]
  exact congrArg z (Fin.ext (Fin.coe_orderIso_apply e i))

/-- Real specialization of `monoLiftRing_one`: `s_1(z) = z` modulo `finCongr`. -/
theorem monoLift_one (n : ℕ) (z : Fin n → ℝ) (i : Fin ((n + 1 - 1).choose 1)) :
    monoLift n 1 z i = z (finCongr (by simp) i) := monoLiftRing_one n z i

/-- Combinatorial identity `(2 + 2 - 1).choose 2 = 3`. -/
theorem card_two_two : (2 + 2 - 1).choose 2 = 3 := by decide

/-- Explicit values of `monoTupleOrderIsoFin 2 2` on `(0,0), (0,1), (1,1)` via `Fin 3`. -/
theorem monoTupleOrderIsoFin_fin_two_two :
    let c : Fin 3 ≃o Fin ((2 + 2 - 1).choose 2) := Fin.castOrderIso card_two_two.symm
    (monoTupleOrderIsoFin 2 2).symm (c 0) = monoTuplePair (by decide : (0 : Fin 2) ≤ 0) ∧
      (monoTupleOrderIsoFin 2 2).symm (c 1) = monoTuplePair (by decide : (0 : Fin 2) ≤ 1) ∧
      (monoTupleOrderIsoFin 2 2).symm (c 2) = monoTuplePair (by decide : (1 : Fin 2) ≤ 1) := by
  intro c; let a0 := monoTuplePair (by decide : (0 : Fin 2) ≤ 0)
  let a1 := monoTuplePair (by decide : (0 : Fin 2) ≤ 1)
  let a2 := monoTuplePair (by decide : (1 : Fin 2) ≤ 1)
  let e := (monoTupleOrderIsoFin 2 2).trans c.symm
  have h01 : (e a0 : ℕ) < e a1 :=
    e.strictMono ((monoTuplePair_lt_iff _ _).2 (Or.inr ⟨rfl, by decide⟩))
  have h12 : (e a1 : ℕ) < e a2 := e.strictMono ((monoTuplePair_lt_iff _ _).2 (Or.inl (by decide)))
  have h2lt : (e a2 : ℕ) < 3 := (e a2).isLt
  have h0 : e a0 = 0 := Fin.ext (by omega); have h1 : e a1 = 1 := Fin.ext (by omega)
  have h2 : e a2 = 2 := Fin.ext (by omega)
  exact ⟨show e.symm 0 = a0 from by rw [← h0, e.symm_apply_apply],
    show e.symm 1 = a1 from by rw [← h1, e.symm_apply_apply],
    show e.symm 2 = a2 from by rw [← h2, e.symm_apply_apply]⟩

/-- For `n = 2, p = 2`, `monoLiftRing 2 2` equals `![z 0 ^ 2, z 0 * z 1, z 1 ^ 2]`. -/
theorem monoLiftRing_fin_two_two {R : Type*} [CommRing R] (z : Fin 2 → R) :
    (fun i : Fin 3 ↦ monoLiftRing 2 2 z (Fin.castOrderIso card_two_two.symm i)) =
      ![z 0 ^ 2, z 0 * z 1, z 1 ^ 2] := by
  obtain ⟨h0, h1, h2⟩ := monoTupleOrderIsoFin_fin_two_two; ext i
  have mk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl; have mk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have mk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl; fin_cases i <;>
    simp only [mk0, mk1, mk2, monoLiftRing_def] <;> [rw [h0]; rw [h1]; rw [h2]] <;>
    simp [monoLiftIdx_def, Fin.prod_univ_two, pow_two]

/-- For `n = 2, p = 2`, `s_2(z) = [z₁², z₁ z₂, z₂²]ᵀ`. -/
theorem monoLift_fin_two_two (z : Fin 2 → ℝ) :
    (fun i : Fin 3 ↦ monoLift 2 2 z (Fin.castOrderIso card_two_two.symm i)) =
      ![z 0 ^ 2, z 0 * z 1, z 1 ^ 2] := monoLiftRing_fin_two_two z

end MonoTuple

/-! ### 2. Histogram equivalence and the upper Schläflian matrix U_p(A) -/

section UpperSchlaflian

/-- Histogram equivalence between `σ : Fin p → Fin n` and `β : MonoTuple n p`. -/
@[expose] def sameHistogram {n p : ℕ} (σ : Fin p → Fin n) (β : MonoTuple n p) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter (fun k : Fin p ↦ σ k = i)).card = monoExpCount β i

instance (n p : ℕ) (σ : Fin p → Fin n) (β : MonoTuple n p) : Decidable (sameHistogram σ β) :=
  inferInstanceAs (Decidable (∀ i : Fin n,
    (Finset.univ.filter (fun k : Fin p ↦ σ k = i)).card = monoExpCount β i))

/-- Definitional expansion of `sameHistogram`. -/
theorem sameHistogram_def {n p : ℕ} (σ : Fin p → Fin n) (β : MonoTuple n p) : sameHistogram σ β =
    (∀ i : Fin n, (Finset.univ.filter (fun k : Fin p ↦ σ k = i)).card = monoExpCount β i) := rfl

/-- Canonical sorted monotone tuple `sortMonoTuple σ` associated to `σ : Fin p → Fin n`. -/
@[expose] def sortMonoTuple {n p : ℕ} (σ : Fin p → Fin n) : MonoTuple n p :=
  ⟨σ ∘ Tuple.sort σ, Tuple.monotone_sort σ⟩

/-- Every `σ : Fin p → Fin n` has the same histogram as `sortMonoTuple σ`. -/
theorem sameHistogram_sortMonoTuple {n p : ℕ} (σ : Fin p → Fin n) :
    sameHistogram σ (sortMonoTuple σ) := fun i ↦ by
  rw [monoExpCount_def]; exact (Finset.card_equiv (Tuple.sort σ) fun k ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl).symm

/-- `sameHistogram σ β` holds if and only if `β = sortMonoTuple σ`. -/
theorem sameHistogram_iff_eq_sortMonoTuple {n p : ℕ} (σ : Fin p → Fin n) (β : MonoTuple n p) :
    sameHistogram σ β ↔ β = sortMonoTuple σ :=
  ⟨fun h ↦ monoExpCount_injective (funext fun i ↦ (h i).symm.trans
    (sameHistogram_sortMonoTuple _ i)), fun h ↦ h ▸ sameHistogram_sortMonoTuple σ⟩

/-- Precomposing `σ` with a permutation preserves `sameHistogram σ β`. -/
theorem sameHistogram_comp_perm {n p : ℕ} (σ : Fin p → Fin n) (π : Equiv.Perm (Fin p))
    (β : MonoTuple n p) : sameHistogram (σ ∘ π) β ↔ sameHistogram σ β :=
  forall_congr' fun i ↦ by
    rw [Finset.card_equiv π (t := Finset.univ.filter fun k : Fin p ↦ σ k = i) fun _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl]

/-- A monotone tuple has the same histogram as `β` if and only if it equals `β`. -/
theorem sameHistogram_monoTuple_iff {n p : ℕ} (α β : MonoTuple n p) :
    sameHistogram α.toFun β ↔ α = β :=
  ⟨fun h ↦ monoExpCount_injective (funext h), fun h ↦ h ▸ fun _ ↦ rfl⟩

/-- Monomial product of `z (σ k)` equals `monoLiftIdx n p z (sortMonoTuple σ)`. -/
theorem prod_eq_monoLiftIdx_sortMonoTuple {R : Type*} [CommRing R] {n p : ℕ}
    (z : Fin n → R) (σ : Fin p → Fin n) :
    (∏ k : Fin p, z (σ k)) = monoLiftIdx n p z (sortMonoTuple σ) :=
  (Fintype.prod_equiv (Tuple.sort σ) _ _ fun _ ↦ rfl).symm

private lemma sortMonoTuple_pair_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    sortMonoTuple ![a, b] = monoTuplePair hab := by
  apply monoExpCount_injective; funext r
  rw [← sameHistogram_sortMonoTuple ![a, b] r, monoExpCount_def, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, monoTuplePair_zero, monoTuplePair_one]
  by_cases har : a = r <;> by_cases hbr : b = r <;> simp [har, hbr]

private lemma sortMonoTuple_pair_comm {n : ℕ} (a b : Fin n) :
    sortMonoTuple ![a, b] = sortMonoTuple ![b, a] := by
  apply monoExpCount_injective; funext r
  rw [← sameHistogram_sortMonoTuple ![a, b] r, ← sameHistogram_sortMonoTuple ![b, a] r,
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases har : a = r <;> by_cases hbr : b = r <;> simp [har, hbr]

private lemma sortMonoTuple_pair_swap {n : ℕ} {a b : Fin n} (hba : b ≤ a) :
    sortMonoTuple ![a, b] = monoTuplePair hba :=
  (sortMonoTuple_pair_comm a b).trans (sortMonoTuple_pair_le hba)

private lemma sameHistogram_pair_iff {n : ℕ} (a b : Fin n) {k l : Fin n} (hkl : k ≤ l) :
    sameHistogram ![a, b] (monoTuplePair hkl) ↔ (a = k ∧ b = l) ∨ (a = l ∧ b = k) := by
  rw [sameHistogram_iff_eq_sortMonoTuple]; constructor
  · intro h; by_cases hab : a ≤ b
    · rw [sortMonoTuple_pair_le hab] at h
      exact Or.inl ⟨(congrFun (congrArg MonoTuple.toFun h) 0).symm,
        (congrFun (congrArg MonoTuple.toFun h) 1).symm⟩
    · rw [sortMonoTuple_pair_swap (lt_of_not_ge hab).le] at h
      exact Or.inr ⟨(congrFun (congrArg MonoTuple.toFun h) 1).symm,
        (congrFun (congrArg MonoTuple.toFun h) 0).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (sortMonoTuple_pair_le hkl).symm
    · exact (sortMonoTuple_pair_swap hkl).symm

private lemma sameHistogram_fin_two_two_iff (σ : Fin 2 → Fin 2) {k l : Fin 2} (hkl : k ≤ l) :
    sameHistogram σ (monoTuplePair hkl) ↔ (σ 0 = k ∧ σ 1 = l) ∨ (σ 0 = l ∧ σ 1 = k) := by
  have hσ : σ = ![σ 0, σ 1] := by ext m; fin_cases m <;> rfl
  conv_lhs => rw [hσ]
  exact sameHistogram_pair_iff (σ 0) (σ 1) hkl

/-- Constructive upper Schläflian matrix `U_p(A)` indexed by `MonoTuple n p`. -/
@[expose] def upperSchlaflianIdx {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (MonoTuple n p) (MonoTuple n p) R := Matrix.of fun α β ↦
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin p → Fin n ↦ sameHistogram σ β), ∏ k : Fin p, A (α k) (σ k)

/-- Definitional expansion of `upperSchlaflianIdx`. -/
theorem upperSchlaflianIdx_def {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) : upperSchlaflianIdx p A α β =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin p → Fin n ↦ sameHistogram σ β),
        ∏ k : Fin p, A (α k) (σ k) := rfl
/-- Entrywise evaluation of `upperSchlaflianIdx`. -/
@[simp, grind =] theorem upperSchlaflianIdx_apply {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) : upperSchlaflianIdx p A α β =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin p → Fin n ↦ sameHistogram σ β),
        ∏ k : Fin p, A (α k) (σ k) := rfl

/-- Constructive upper Schläflian matrix `U_p(A)` of size `((n + p - 1).choose p)`. -/
@[expose] def upperSchlaflian {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) R :=
  Matrix.reindex (monoTupleOrderIsoFin n p) (monoTupleOrderIsoFin n p) (upperSchlaflianIdx p A)

/-- Definitional expansion of `upperSchlaflian`. -/
theorem upperSchlaflian_def {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : upperSchlaflian p A =
      Matrix.reindex (monoTupleOrderIsoFin n p) (monoTupleOrderIsoFin n p)
        (upperSchlaflianIdx p A) := rfl
/-- Entrywise evaluation of `upperSchlaflian` at reindexed monotone tuples. -/
@[simp, grind =] theorem upperSchlaflian_apply {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) :
    upperSchlaflian p A (monoTupleOrderIsoFin n p α) (monoTupleOrderIsoFin n p β) =
      upperSchlaflianIdx p A α β := by simp [upperSchlaflian]

/-- Indexed power-transformation identity: `s_p(A z) = U_p(A) s_p(z)` over `R`. -/
theorem monoLiftIdx_mulVec {R : Type*} [CommRing R] (n p : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    monoLiftIdx n p (A *ᵥ z) = upperSchlaflianIdx p A *ᵥ monoLiftIdx n p z := by
  ext α; simp only [monoLiftIdx_def, Matrix.mulVec, dotProduct]; rw [Fintype.prod_sum]
  have hsplit : (∑ σ : Fin p → Fin n, ∏ k : Fin p, A (α k) (σ k) * z (σ k)) =
      ∑ σ : Fin p → Fin n, (∏ k : Fin p, A (α k) (σ k)) * monoLiftIdx n p z (sortMonoTuple σ) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [Finset.prod_mul_distrib, prod_eq_monoLiftIdx_sortMonoTuple]
  rw [hsplit, ← Finset.sum_fiberwise Finset.univ sortMonoTuple]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hfilt : (Finset.univ.filter fun σ : Fin p → Fin n ↦ sortMonoTuple σ = β) =
      Finset.univ.filter fun σ : Fin p → Fin n ↦ sameHistogram σ β := by
    ext σ; simp [sameHistogram_iff_eq_sortMonoTuple, eq_comm]
  rw [hfilt, upperSchlaflianIdx_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun σ hσ ↦ by
    rw [← (sameHistogram_iff_eq_sortMonoTuple σ β).1 (Finset.mem_filter.1 hσ).2]; rfl

/-- Power-transformation identity: `s_p(A z) = U_p(A) s_p(z)` over any commutative ring `R`. -/
theorem monoLiftRing_mulVec {R : Type*} [CommRing R] (n p : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    monoLiftRing n p (A *ᵥ z) = upperSchlaflian p A *ᵥ monoLiftRing n p z := by
  ext i; let e := monoTupleOrderIsoFin n p
  rw [← e.apply_symm_apply i, monoLiftRing_apply, congrFun (monoLiftIdx_mulVec n p A z) (e.symm i)]
  simp only [Matrix.mulVec, dotProduct]; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  change upperSchlaflianIdx p A (e.symm i) β * monoLiftIdx n p z β =
    upperSchlaflian p A (e (e.symm i)) (e β) * monoLiftRing n p z (e β)
  rw [upperSchlaflian_apply, monoLiftRing_apply]

/-- Real specialization of the power-transformation identity: `s_p(A z) = U_p(A) s_p(z)`. -/
theorem monoLift_mulVec (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    monoLift n p (A *ᵥ z) = upperSchlaflian p A *ᵥ monoLift n p z := monoLiftRing_mulVec n p A z

/-- Linear independence of `monoLiftIdx` over any infinite integral domain `R`. -/
theorem eq_zero_of_mulVec_monoLiftIdx_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {n p : ℕ} {D : Matrix (MonoTuple n p) (MonoTuple n p) R}
    (hD : ∀ z : Fin n → R, D *ᵥ monoLiftIdx n p z = 0) : D = 0 := by
  ext α β; let e := fun γ : MonoTuple n p ↦ Finsupp.equivFunOnFinite.symm (monoExpCount γ)
  have he_inj : Function.Injective e :=
    Finsupp.equivFunOnFinite.symm.injective.comp monoExpCount_injective
  let P : MvPolynomial (Fin n) R := ∑ γ : MonoTuple n p, MvPolynomial.monomial (e γ) (D α γ)
  have hP0 : P = 0 := MvPolynomial.funext fun z ↦ by
    have hz := congrFun (hD z) α; simp only [P, map_sum, MvPolynomial.eval_monomial, map_zero,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), show ∀ x i, e x i = monoExpCount x i from
        fun _ _ ↦ rfl]
    simpa [Matrix.mulVec, dotProduct, monoLiftIdx_eq_prod_pow] using hz
  have hcoeff : P.coeff (e β) = 0 := by rw [hP0]; simp
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single β (fun γ _ hγ ↦ ite_eq_right (fun h ↦ absurd (he_inj h) hγ))
    (fun h ↦ absurd (Finset.mem_univ β) h), ite_eq_left rfl] at hcoeff; exact hcoeff

/-- Linear independence of `monoLiftRing` over any infinite integral domain `R` (e.g. `ℝ`, `ℂ`). -/
theorem eq_zero_of_mulVec_monoLiftRing_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {n p : ℕ} {D : Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) R}
    (hD : ∀ z : Fin n → R, D *ᵥ monoLiftRing n p z = 0) : D = 0 := by
  let e := monoTupleOrderIsoFin n p
  have hD'0 : D.reindex e.symm.toEquiv e.symm.toEquiv = 0 :=
    eq_zero_of_mulVec_monoLiftIdx_eq_zero fun z ↦ by
      ext α; have hz := congrFun (hD z) (e α)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hz ⊢; rw [← e.sum_comp] at hz
      convert hz using 2 with β _; simp [monoLiftRing_def, e]
  ext i j; simpa [e] using congrFun (congrFun hD'0 (e.symm i)) (e.symm j)

/-- Uniqueness of `upperSchlaflian p A` in `M s_p(z) = s_p(A z)` over infinite domains. -/
theorem eq_upperSchlaflian_of_monoLiftRing_mulVec {R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {M : Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) R}
    (hM : ∀ z : Fin n → R, M *ᵥ monoLiftRing n p z = monoLiftRing n p (A *ᵥ z)) :
    M = upperSchlaflian p A :=
  sub_eq_zero.1 <| eq_zero_of_mulVec_monoLiftRing_eq_zero fun z ↦ by
    rw [Matrix.sub_mulVec, hM z, monoLiftRing_mulVec, sub_self]

/-- Uniqueness of `upperSchlaflian p A` in `M s_p(z) = s_p(A z)` over `ℝ`. -/
theorem eq_upperSchlaflian_of_monoLift_mulVec {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) ℝ}
    (hM : ∀ z : Fin n → ℝ, M *ᵥ monoLift n p z = monoLift n p (A *ᵥ z)) :
    M = upperSchlaflian p A := eq_upperSchlaflian_of_monoLiftRing_mulVec A hM

/-- Indexed diagonal formula: `U_p(diag lam)` is diagonal with entries `∏ k, lam (α k)`. -/
theorem upperSchlaflianIdx_diagonal {R : Type*} [CommRing R] (p : ℕ) {n : ℕ} (lam : Fin n → R) :
    upperSchlaflianIdx p (Matrix.diagonal lam) =
      Matrix.diagonal (fun α : MonoTuple n p ↦ ∏ k : Fin p, lam (α k)) := by
  ext α β; rw [upperSchlaflianIdx_apply]
  have hterm : ∀ σ : Fin p → Fin n, (∏ k : Fin p, Matrix.diagonal lam (α k) (σ k)) =
      if σ = α.toFun then ∏ k : Fin p, lam (α k) else 0 := fun σ ↦ by
    by_cases hσ : σ = α.toFun
    · subst hσ; simp
    · rw [ite_eq_right hσ]; obtain ⟨k, hk⟩ : ∃ k : Fin p, α.toFun k ≠ σ k := by
        by_contra h; push Not at h; exact hσ (funext fun k ↦ (h k).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne lam hk)
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    sameHistogram_monoTuple_iff]; by_cases hαβ : α = β <;> simp [hαβ]

/-- Reindexed diagonal formula: `U_p(diag lam)` has diagonal `∏ k, lam k ^ monoExpCount α k`. -/
theorem upperSchlaflian_diagonal {R : Type*} [CommRing R] (p : ℕ) {n : ℕ} (lam : Fin n → R) :
    upperSchlaflian p (Matrix.diagonal lam) = Matrix.diagonal (fun i : Fin ((n + p - 1).choose p) ↦
      ∏ k : Fin n, lam k ^ monoExpCount ((monoTupleOrderIsoFin n p).symm i) k) := by
  rw [upperSchlaflian_def, upperSchlaflianIdx_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; have heq : ((monoTupleOrderIsoFin n p : MonoTuple n p ≃ _).symm i) =
        (monoTupleOrderIsoFin n p).symm i := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply_eq, heq]
    exact monoLiftIdx_eq_prod_pow n p lam ((monoTupleOrderIsoFin n p).symm i)
  · simp [hij]

/-- `upperSchlaflianIdx p 1 = 1` over any commutative ring `R`. -/
@[simp] theorem upperSchlaflianIdx_one {R : Type*} [CommRing R] (p n : ℕ) :
    upperSchlaflianIdx p (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Matrix.diagonal_one, upperSchlaflianIdx_diagonal]; simp [Matrix.diagonal_one]

/-- `upperSchlaflian p 1 = 1` over any commutative ring `R`. -/
@[simp] theorem upperSchlaflian_one {R : Type*} [CommRing R] (p n : ℕ) :
    upperSchlaflian p (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [upperSchlaflian_def, upperSchlaflianIdx_one]
  exact (Matrix.reindexRingEquiv R (monoTupleOrderIsoFin n p).toEquiv).map_one

/-- Multiplicativity of `upperSchlaflianIdx` over any commutative ring `R`. -/
theorem upperSchlaflianIdx_mul {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    upperSchlaflianIdx p (A * B) = upperSchlaflianIdx p A * upperSchlaflianIdx p B := by
  ext α γ; rw [upperSchlaflianIdx_apply, Matrix.mul_apply]
  simp_rw [show ∀ τ : Fin p → Fin n, (∏ k : Fin p, (A * B) (α k) (τ k)) =
      ∑ σ : Fin p → Fin n, (∏ k : Fin p, A (α k) (σ k)) * (∏ k : Fin p, B (σ k) (τ k)) from
    fun τ ↦ by simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise Finset.univ (sortMonoTuple (n := n) (p := p))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show (Finset.univ.filter fun σ : Fin p → Fin n ↦ sortMonoTuple σ = β) =
      Finset.univ.filter fun σ : Fin p → Fin n ↦ sameHistogram σ β by
    ext σ; simp [sameHistogram_iff_eq_sortMonoTuple, eq_comm],
    upperSchlaflianIdx_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hsort : β = sortMonoTuple σ := (sameHistogram_iff_eq_sortMonoTuple σ β).1
    (Finset.mem_filter.1 hσ).2
  let π : Equiv.Perm (Fin p) := Tuple.sort σ
  have hσπ : ∀ k : Fin p, σ (π k) = β k := fun k ↦ by rw [hsort]; rfl
  rw [← Finset.mul_sum]; congr 1; symm; rw [upperSchlaflianIdx_apply]
  rw [show ∑ τ ∈ Finset.univ.filter (fun τ : Fin p → Fin n ↦ sameHistogram τ γ),
      (∏ k : Fin p, B (σ k) (τ k)) = ∑ τ ∈ Finset.univ.filter (fun τ : Fin p → Fin n ↦
        sameHistogram τ γ), (∏ k : Fin p, B (β k) (τ (π k))) from
    Finset.sum_congr rfl fun τ _ ↦ (Fintype.prod_equiv π _ _ fun k ↦ by rw [hσπ k]).symm]
  symm; refine Finset.sum_equiv (Equiv.arrowCongr π⁻¹ (Equiv.refl (Fin n)))
    (fun τ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (sameHistogram_comp_perm τ π γ).symm) (fun _ _ ↦ rfl)

/-- Multiplicativity of `upperSchlaflian`: `U_p(A * B) = U_p(A) * U_p(B)` over `R`. -/
theorem upperSchlaflian_mul {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    upperSchlaflian p (A * B) = upperSchlaflian p A * upperSchlaflian p B := by
  let φ := Matrix.reindexAlgEquiv R R (monoTupleOrderIsoFin n p).toEquiv
  change φ (upperSchlaflianIdx p (A * B)) = φ (upperSchlaflianIdx p A) * φ (upperSchlaflianIdx p B)
  rw [upperSchlaflianIdx_mul, map_mul]

/-- Functoriality of `upperSchlaflianIdx` under ring homomorphisms `φ : R →+* S`. -/
theorem upperSchlaflianIdx_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (upperSchlaflianIdx p A).map φ = upperSchlaflianIdx p (A.map φ) := by
  ext α β; simp [upperSchlaflianIdx_apply, map_sum, map_prod]

/-- Functoriality of `upperSchlaflian` under ring homomorphisms `φ : R →+* S`. -/
theorem upperSchlaflian_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (upperSchlaflian p A).map φ = upperSchlaflian p (A.map φ) := by
  ext i j; simp [upperSchlaflian_def, upperSchlaflianIdx_apply, map_sum, map_prod]

private lemma sum_pi_fin_two {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ σ : Fin 2 → Fin 2, f σ = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) f (fun p ↦ f ![p.1, p.2])
    (fun σ ↦ by congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ac_rfl

/-- Explicit `3 × 3` formula for `upperSchlaflian 2 A` when `n = 2` (reindexed to `Fin 3`). -/
theorem upperSchlaflian_fin_two_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex (Fin.castOrderIso card_two_two).toEquiv
        (Fin.castOrderIso card_two_two).toEquiv (upperSchlaflian 2 A) = Matrix.of
      ![ ![A 0 0 ^ 2, 2 * A 0 0 * A 0 1, A 0 1 ^ 2],
         ![A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1],
         ![A 1 0 ^ 2, 2 * A 1 0 * A 1 1, A 1 1 ^ 2] ] := by
  obtain ⟨h0, h1, h2⟩ := monoTupleOrderIsoFin_fin_two_two
  have mk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl; have mk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have mk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl; ext i j
  change upperSchlaflianIdx 2 A
    ((monoTupleOrderIsoFin 2 2).symm (Fin.castOrderIso card_two_two.symm i))
    ((monoTupleOrderIsoFin 2 2).symm (Fin.castOrderIso card_two_two.symm j)) = _
  rw [upperSchlaflianIdx_apply, Finset.sum_filter, sum_pi_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [mk0, mk1, mk2, h0, h1, h2,
    sameHistogram_fin_two_two_iff, Fin.prod_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, monoTuplePair_zero, monoTuplePair_one] <;> simp (config :=
      { decide := true }) only [↓reduceIte, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

private lemma forall_le_of_sameHistogram_of_forall_le {n p : ℕ} (α β : MonoTuple n p)
    {σ : Fin p → Fin n} (hσ : sameHistogram σ β) (hle : ∀ k : Fin p, α k ≤ σ k) :
    ∀ k : Fin p, α k ≤ β k := fun k₀ ↦ by
  by_contra hnot; let a := β k₀
  have hβ_lt : (k₀ : ℕ) < (Finset.univ.filter (fun k : Fin p ↦ β k ≤ a)).card :=
    (lt_card_filter_le_iff β k₀ a).2 le_rfl
  have hα_nlt : ¬ (k₀ : ℕ) < (Finset.univ.filter (fun k : Fin p ↦ α k ≤ a)).card :=
    (lt_card_filter_le_iff α k₀ a).not.2 hnot
  have hσ_card : (Finset.univ.filter (fun k : Fin p ↦ σ k ≤ a)).card =
      (Finset.univ.filter (fun k : Fin p ↦ β k ≤ a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.Iic a) (f := σ)
      (fun k hk ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hk).2),
      Finset.card_eq_sum_card_fiberwise (t := Finset.Iic a) (f := β.toFun)
      (fun k hk ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hk).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have heq : ∀ f : Fin p → Fin n, (Finset.univ.filter (fun k ↦ f k ≤ a)).filter (fun k ↦ f k = j)
        = Finset.univ.filter (fun k ↦ f k = j) := fun f ↦ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hk ↦ hk ▸ Finset.mem_Iic.1 hj
    rw [heq σ, heq β.toFun]; exact hσ j
  have hα_card : (Finset.univ.filter (fun k : Fin p ↦ σ k ≤ a)).card ≤
      (Finset.univ.filter (fun k : Fin p ↦ α k ≤ a)).card := Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact (hle k).trans hk
  omega

private lemma eq_of_sameHistogram_self_of_forall_le {n p : ℕ} (α : MonoTuple n p)
    {σ : Fin p → Fin n} (hσ : sameHistogram σ α) (hle : ∀ k : Fin p, α k ≤ σ k) :
    σ = α.toFun := by
  have hsort : sortMonoTuple σ = α := ((sameHistogram_iff_eq_sortMonoTuple σ α).1 hσ).symm
  have hsum : ∑ k : Fin p, (σ k : ℕ) = ∑ k : Fin p, (α k : ℕ) :=
    (Fintype.sum_equiv (Tuple.sort σ) (fun k ↦ (σ (Tuple.sort σ k) : ℕ))
      (fun k ↦ (σ k : ℕ)) fun _ ↦ rfl).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [← hsort]; rfl)
  have hdiff : ∑ j : Fin p, ((σ j : ℕ) - (α j : ℕ)) = 0 := by
    rw [Finset.sum_tsub_distrib (s := Finset.univ) (fun j _ ↦ show (α j : ℕ) ≤ σ j from hle j),
      hsum, Nat.sub_self]
  rw [Finset.sum_eq_zero_iff] at hdiff; ext k
  exact Nat.le_antisymm (Nat.le_of_sub_eq_zero (hdiff k (Finset.mem_univ k))) (hle k)

/-- If `T` is upper triangular, then `upperSchlaflianIdx p T` is upper triangular. -/
theorem upperSchlaflianIdx_isUpperTriangular {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (upperSchlaflianIdx p T).IsUpperTriangular := fun α β hβα ↦ by
  rw [upperSchlaflianIdx_apply]; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  by_contra h0; obtain ⟨k, hk⟩ : ∃ k : Fin p, σ k < α k := by
    by_contra hle; push Not at hle; exact absurd (MonoTuple.le_of_forall_le
      (forall_le_of_sameHistogram_of_forall_le α β (Finset.mem_filter.1 hσ).2 hle))
      (not_le_of_gt (show β < α from hβα))
  exact h0 (Finset.prod_eq_zero (Finset.mem_univ k) (hT hk))

/-- Diagonal entries of `upperSchlaflianIdx p T` when `T` is upper triangular. -/
theorem upperSchlaflianIdx_isUpperTriangular_diag {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (α : MonoTuple n p) :
    upperSchlaflianIdx p T α α = ∏ k : Fin p, T (α k) (α k) := by
  rw [upperSchlaflianIdx_apply]; refine Finset.sum_eq_single α.toFun (fun σ hσ hne ↦ ?_)
    (fun h ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ rfl⟩) h)
  obtain ⟨k, hk⟩ : ∃ k : Fin p, σ k < α k := by
    by_contra hle; push Not at hle
    exact hne (eq_of_sameHistogram_self_of_forall_le α (Finset.mem_filter.1 hσ).2 hle)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hT hk)

/-- If `T` is upper triangular, then `upperSchlaflian p T` is upper triangular. -/
theorem upperSchlaflian_isUpperTriangular {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (upperSchlaflian p T).IsUpperTriangular := fun _ _ hji ↦
  upperSchlaflianIdx_isUpperTriangular hT ((monoTupleOrderIsoFin n p).symm.strictMono hji)

/-- Diagonal entries of `upperSchlaflian p T` when `T` is upper triangular. -/
theorem upperSchlaflian_isUpperTriangular_diag {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular)
    (i : Fin ((n + p - 1).choose p)) :
    upperSchlaflian p T i i = ∏ k : Fin p,
      T ((monoTupleOrderIsoFin n p).symm i k) ((monoTupleOrderIsoFin n p).symm i k) :=
  upperSchlaflianIdx_isUpperTriangular_diag hT _

end UpperSchlaflian

/-! ### 3. The lower Schläflian matrix L_p(A) and its spectral theorem -/

section LowerSchlaflian

/-- Constructive lower Schläflian matrix `L_p(A)` indexed by `MonoTuple n p`. -/
@[expose] def lowerSchlaflianIdx {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (MonoTuple n p) (MonoTuple n p) R :=
  Matrix.of fun α β ↦ ∑ k₀ : Fin p, ∑ j : Fin n,
    if sameHistogram (Function.update α.toFun k₀ j) β then A (α k₀) j else 0

/-- Definitional expansion of `lowerSchlaflianIdx`. -/
theorem lowerSchlaflianIdx_def {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) : lowerSchlaflianIdx p A α β =
      ∑ k₀ : Fin p, ∑ j : Fin n,
        if sameHistogram (Function.update α.toFun k₀ j) β then A (α k₀) j else 0 := rfl
/-- Entrywise evaluation of `lowerSchlaflianIdx`. -/
@[simp, grind =] theorem lowerSchlaflianIdx_apply {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) : lowerSchlaflianIdx p A α β =
      ∑ k₀ : Fin p, ∑ j : Fin n,
        if sameHistogram (Function.update α.toFun k₀ j) β then A (α k₀) j else 0 := rfl

/-- Constructive lower Schläflian matrix `L_p(A)` of size `((n + p - 1).choose p)` over `R`. -/
@[expose] def lowerSchlaflian {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) R :=
  Matrix.reindex (monoTupleOrderIsoFin n p) (monoTupleOrderIsoFin n p) (lowerSchlaflianIdx p A)

/-- Definitional expansion of `lowerSchlaflian`. -/
theorem lowerSchlaflian_def {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : lowerSchlaflian p A =
      Matrix.reindex (monoTupleOrderIsoFin n p) (monoTupleOrderIsoFin n p)
        (lowerSchlaflianIdx p A) := rfl
/-- Entrywise evaluation of `lowerSchlaflian` at reindexed monotone tuples. -/
@[simp, grind =] theorem lowerSchlaflian_apply {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : MonoTuple n p) :
    lowerSchlaflian p A (monoTupleOrderIsoFin n p α) (monoTupleOrderIsoFin n p β) =
      lowerSchlaflianIdx p A α β := by simp [lowerSchlaflian]

/-- Additivity of `lowerSchlaflian`. -/
theorem lowerSchlaflian_add {R : Type*} [CommRing R] (p : ℕ) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    lowerSchlaflian p (A + B) = lowerSchlaflian p A + lowerSchlaflian p B := by
  ext i j; simp only [lowerSchlaflian_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, lowerSchlaflianIdx_apply]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_; split_ifs <;> ring

/-- Scalar homogeneity of `lowerSchlaflian`. -/
theorem lowerSchlaflian_smul {R : Type*} [CommRing R] (p : ℕ) {n : ℕ} (c : R)
    (A : Matrix (Fin n) (Fin n) R) : lowerSchlaflian p (c • A) = c • lowerSchlaflian p A := by
  ext i j; simp only [lowerSchlaflian_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, lowerSchlaflianIdx_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_; split_ifs <;> ring

/-- Functoriality of `lowerSchlaflian` under ring homomorphisms `φ : R →+* S`. -/
theorem lowerSchlaflian_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (lowerSchlaflian p A).map φ = lowerSchlaflian p (A.map φ) := by
  ext i j; simp only [Matrix.map_apply, lowerSchlaflian_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, lowerSchlaflianIdx_apply, map_sum]
  refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_; split_ifs <;> simp

/-- The lower Schläflian map `A ↦ L_p(A)` bundled as an `ℝ`-linear map. -/
@[expose] def lowerSchlaflianLinearMap (n p : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
    Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) ℝ where
  toFun := lowerSchlaflian p; map_add' := lowerSchlaflian_add p; map_smul' := lowerSchlaflian_smul p

/-- Definitional expansion of `lowerSchlaflianLinearMap`. -/
theorem lowerSchlaflianLinearMap_def (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerSchlaflianLinearMap n p A = lowerSchlaflian p A := rfl
/-- Evaluation of `lowerSchlaflianLinearMap`. -/
@[simp, grind =] theorem lowerSchlaflianLinearMap_apply (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerSchlaflianLinearMap n p A = lowerSchlaflian p A := rfl

private lemma matrix_hasDerivAt_of_entrywise_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} [Finite p] [Finite q] {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : ∀ i : p, ∀ j : q, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) : HasDerivAt f f' t₀ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q; classical
  rw [hasDerivAt_iff_hasFDerivAt]; refine HasFDerivAt.of_isLittleOTVS ?_
  have hsum := Asymptotics.IsLittleOTVS.sum (s := Finset.univ) fun i _ ↦
    Asymptotics.IsLittleOTVS.sum (s := Finset.univ) fun j _ ↦ by
      let s : 𝕜 →L[𝕜] Matrix p q 𝕜 :=
        ContinuousLinearMap.toSpanSingleton 𝕜 (Matrix.single i j (1 : 𝕜))
      simpa [s, Function.comp_def, smul_eq_mul] using
        s.isBigOTVS_comp.trans_isLittleOTVS (h i j).hasFDerivAt.isLittleOTVS
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  ext a b; simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply,
    Matrix.sub_apply]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ b) h)]; simp

private lemma matrix_hasDerivAt_entrywise_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : HasDerivAt f f' t₀) (i : p) (j : q) : HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ := by
  let e : Matrix p q 𝕜 →L[𝕜] 𝕜 := ⟨Matrix.entryLinearMap 𝕜 𝕜 i j, continuous_id.matrix_elem i j⟩
  rw [hasDerivAt_iff_hasFDerivAt]; refine HasFDerivAt.of_isLittleOTVS ?_
  refine (e.isBigOTVS_comp.trans_isLittleOTVS h.hasFDerivAt.isLittleOTVS).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl; simp [e, smul_eq_mul]; rfl

private lemma matrix_hasDerivAt_unique_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {M₁ M₂ : Matrix p q 𝕜} {t₀ : 𝕜}
    (h1 : HasDerivAt f M₁ t₀) (h2 : HasDerivAt f M₂ t₀) : M₁ = M₂ := by
  ext i j; exact (matrix_hasDerivAt_entrywise_field h1 i j).unique
    (matrix_hasDerivAt_entrywise_field h2 i j)

private lemma hasDerivAt_upperSchlaflianIdx_of_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n p : ℕ} {M : 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hM0 : M 0 = 1) (hM : ∀ i j : Fin n, HasDerivAt (fun t ↦ M t i j) (A i j) 0) :
    HasDerivAt (fun t ↦ upperSchlaflianIdx p (M t)) (lowerSchlaflianIdx p A) 0 := by
  refine matrix_hasDerivAt_of_entrywise_field fun α β ↦ ?_
  have hentry : HasDerivAt
      (fun t ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Fin p → Fin n ↦ sameHistogram σ β),
        ∏ k : Fin p, M t (α k) (σ k))
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin p → Fin n ↦ sameHistogram σ β),
        ∑ k₀ : Fin p, (∏ k ∈ Finset.univ.erase k₀, M 0 (α k) (σ k)) * A (α k₀) (σ k₀)) 0 :=
    HasDerivAt.fun_sum fun σ _ ↦ by
      simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun k t ↦ M t (α k) (σ k))
          (fun k _ ↦ hM (α k) (σ k))
  refine hentry.congr_deriv ?_; simp only [hM0, Matrix.one_apply, lowerSchlaflianIdx_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  simp_rw [show ∀ σ : Fin p → Fin n,
      (∏ k ∈ Finset.univ.erase k₀, (if α k = σ k then (1 : 𝕜) else 0)) * A (α k₀) (σ k₀) =
        if σ = Function.update α.toFun k₀ (σ k₀) then A (α k₀) (σ k₀) else 0 from fun σ ↦ by
    by_cases hσ : σ = Function.update α.toFun k₀ (σ k₀)
    · rw [ite_eq_left hσ, Finset.prod_eq_one (fun k hk ↦ by
        rw [ite_eq_left (by rw [hσ, Function.update_of_ne (Finset.ne_of_mem_erase hk)])]), one_mul]
    · rw [ite_eq_right hσ]; obtain ⟨k, hk, hne⟩ : ∃ k : Fin p, k ≠ k₀ ∧ α k ≠ σ k := by
        by_contra h; push Not at h; apply hσ; funext k; by_cases hk : k = k₀
        · subst hk; simp
        · rw [Function.update_of_ne hk]; exact (h k hk).symm
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
        (ite_eq_right hne), zero_mul]]
  rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ (fun σ : Fin p → Fin n ↦ σ k₀)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← show (if sameHistogram (Function.update α.toFun k₀ j) β then
      (if Function.update α.toFun k₀ j =
          Function.update α.toFun k₀ ((Function.update α.toFun k₀ j) k₀)
        then A (α k₀) ((Function.update α.toFun k₀ j) k₀) else 0) else 0) =
      if sameHistogram (Function.update α.toFun k₀ j) β then A (α k₀) j else 0 by
    simp [Function.update_self]]
  refine Finset.sum_eq_single (Function.update α.toFun k₀ j) (fun σ hσ hne ↦ by
    rw [(Finset.mem_filter.1 hσ).2, ite_eq_right hne, ite_self]) (fun h ↦ absurd
      (Finset.mem_filter.2 ⟨Finset.mem_univ (Function.update α.toFun k₀ j),
        Function.update_self k₀ j α.toFun⟩) h)

/-- Differentiating `U_p(1 + t • A)` at `t = 0` yields `L_p(A)` over `𝕜`. -/
theorem hasDerivAt_upperSchlaflian_one_add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n p : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ upperSchlaflian p (1 + t • A)) (lowerSchlaflian p A) 0 := by
  have hidx : HasDerivAt (fun t : 𝕜 ↦ upperSchlaflianIdx p (1 + t • A))
      (lowerSchlaflianIdx p A) 0 :=
    hasDerivAt_upperSchlaflianIdx_of_hasDerivAt (by simp) fun i j ↦ by
      simpa [smul_eq_mul] using ((hasDerivAt_id (0 : 𝕜)).mul_const (A i j)).const_add
        ((1 : Matrix _ _ 𝕜) i j)
  exact matrix_hasDerivAt_of_entrywise_field fun i j ↦ matrix_hasDerivAt_entrywise_field hidx
    ((monoTupleOrderIsoFin n p).symm i) ((monoTupleOrderIsoFin n p).symm j)

/-- Complex specialization of `hasDerivAt_upperSchlaflian_one_add`. -/
theorem hasDerivAt_upperSchlaflian_one_add_complex {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ ↦ upperSchlaflian p (1 + t • A)) (lowerSchlaflian p A) 0 :=
  hasDerivAt_upperSchlaflian_one_add A

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_zero_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) 0 := by
  let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1
    fun M ↦ by simpa using Matrix.norm_apply_le_linfty_opNorm M i j
  refine (e.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const A 0)).congr_deriv ?_
  change (NormedSpace.exp ((0 : ℝ) • A) * A) i j = A i j
  simp [zero_smul, NormedSpace.exp_zero]

/-- Lie-differentiation identity: `d/dt|_{t=0} U_p(exp (t • A)) = L_p(A)`. -/
theorem hasDerivAt_upperSchlaflian_exp {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ upperSchlaflian p (NormedSpace.exp (t • A)))
      (lowerSchlaflian p A) 0 := by
  have hidx := hasDerivAt_upperSchlaflianIdx_of_hasDerivAt (p := p)
    (by simp [zero_smul, NormedSpace.exp_zero]) (hasDerivAt_exp_smul_zero_real A)
  exact matrix_hasDerivAt_of_entrywise_field fun i j ↦ matrix_hasDerivAt_entrywise_field hidx
    ((monoTupleOrderIsoFin n p).symm i) ((monoTupleOrderIsoFin n p).symm j)

private lemma hasDerivAt_monoLiftIdx_of_ode {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {z : ℝ → Fin n → ℝ} {t : ℝ} (hz : HasDerivAt z (A *ᵥ z t) t) :
    HasDerivAt (fun s ↦ monoLiftIdx n p (z s))
      (lowerSchlaflianIdx p A *ᵥ monoLiftIdx n p (z t)) t := by
  refine hasDerivAt_pi.2 fun α ↦ ?_
  refine (show HasDerivAt (fun s ↦ ∏ k : Fin p, z s (α k))
      (∑ k₀ : Fin p, (∏ k ∈ Finset.univ.erase k₀, z t (α k)) * ((A *ᵥ z t) (α k₀))) t by
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k s ↦ z s (α k)) (fun k _ ↦ hasDerivAt_pi.1 hz (α k))).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, lowerSchlaflianIdx_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : z t j * (∏ k ∈ Finset.univ.erase k₀, z t (α k)) =
      ∏ k : Fin p, z t ((Function.update α.toFun k₀ j) k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ z t ((Function.update α.toFun k₀ j) k))
      (Finset.mem_univ k₀), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [show (∏ k ∈ Finset.univ.erase k₀, z t (α k)) * (A (α k₀) j * z t j) =
      A (α k₀) j * monoLiftIdx n p (z t) (sortMonoTuple (Function.update α.toFun k₀ j)) by
      rw [← prod_eq_monoLiftIdx_sortMonoTuple, ← hmul]; ring,
    ← show (if sameHistogram (Function.update α.toFun k₀ j) (sortMonoTuple
          (Function.update α.toFun k₀ j)) then A (α k₀) j else 0) * monoLiftIdx n p (z t)
        (sortMonoTuple (Function.update α.toFun k₀ j)) = A (α k₀) j * monoLiftIdx n p (z t)
        (sortMonoTuple (Function.update α.toFun k₀ j)) by
      rw [ite_eq_left (sameHistogram_sortMonoTuple _)]]
  symm; refine Finset.sum_eq_single (sortMonoTuple (Function.update α.toFun k₀ j))
    (fun β _ hβ ↦ by
      rw [ite_eq_right (mt (sameHistogram_iff_eq_sortMonoTuple _ _).1 hβ), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)

/-- Lifted ODE identity: `z'(t) = A *ᵥ z(t)` implies `d/dt s_p(z(t)) = L_p(A) *ᵥ s_p(z(t))`. -/
theorem hasDerivAt_monoLift_of_ode {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {z : ℝ → Fin n → ℝ} {t : ℝ} (hz : HasDerivAt z (A *ᵥ z t) t) :
    HasDerivAt (fun s ↦ monoLift n p (z s)) (lowerSchlaflian p A *ᵥ monoLift n p (z t)) t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_; simp only [monoLift_def, monoLiftRing_def]
  refine (hasDerivAt_pi.1 (hasDerivAt_monoLiftIdx_of_ode (p := p) A hz)
    ((monoTupleOrderIsoFin n p).symm i)).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct]; rw [← (monoTupleOrderIsoFin n p).sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  change _ = lowerSchlaflian p A i (monoTupleOrderIsoFin n p β) *
    monoLiftRing n p (z t) (monoTupleOrderIsoFin n p β)
  conv_rhs => rw [← (monoTupleOrderIsoFin n p).apply_symm_apply i, lowerSchlaflian_apply,
    monoLiftRing_apply]

private lemma hasDerivAt_exp_mulVec_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z₀ : Fin n → ℝ) (t : ℝ) : HasDerivAt (fun s ↦ NormedSpace.exp (s • A) *ᵥ z₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀)) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : ∀ i j : Fin n, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := fun i j ↦ by
    let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1
      fun M ↦ by simpa using Matrix.norm_apply_le_linfty_opNorm M i j
    have hcomp := hasDerivAt_iff_tendsto.1 (e.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const A t))
    have he : (⇑e) = fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j := rfl
    simp_rw [Function.comp_def, he] at hcomp; rw [hasDerivAt_iff_tendsto]; exact hcomp
  have hcomm : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
    open scoped Matrix.Norms.Operator in exact (((Commute.refl A).smul_left t).exp_left).eq
  rw [hcomm] at hexp; refine hasDerivAt_pi.2 fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hexp i j).mul_const (z₀ j)).congr_deriv ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]

/-- Uniqueness of `L_p(A)` in the lifted ODE identity along all solutions of `z' = A z`. -/
theorem eq_lowerSchlaflian_of_ode {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) ℝ}
    (hM : ∀ z : ℝ → Fin n → ℝ, (∀ t, HasDerivAt z (A *ᵥ z t) t) →
      ∀ t, HasDerivAt (fun s ↦ monoLift n p (z s)) (M *ᵥ monoLift n p (z t)) t) :
    M = lowerSchlaflian p A := by
  refine sub_eq_zero.1 <| eq_zero_of_mulVec_monoLiftRing_eq_zero fun z₀ ↦ ?_
  let z : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ z₀
  have hz : ∀ t, HasDerivAt z (A *ᵥ z t) t := hasDerivAt_exp_mulVec_real A z₀
  have hz0 : z 0 = z₀ := by simp [z, zero_smul, NormedSpace.exp_zero]
  have h1 := hM z hz 0; have h2 := hasDerivAt_monoLift_of_ode (p := p) A (hz 0)
  rw [hz0] at h1 h2; rw [Matrix.sub_mulVec, sub_eq_zero]; exact h1.unique h2

/-- Explicit `3 × 3` formula for `lowerSchlaflian 2 A` when `n = 2` (reindexed to `Fin 3`). -/
theorem lowerSchlaflian_fin_two_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex (Fin.castOrderIso card_two_two).toEquiv
        (Fin.castOrderIso card_two_two).toEquiv (lowerSchlaflian 2 A) =
      Matrix.of ![ ![2 * A 0 0, 2 * A 0 1, 0], ![A 1 0, A 0 0 + A 1 1, A 0 1],
        ![0, 2 * A 1 0, 2 * A 1 1] ] := by
  obtain ⟨h0, h1, h2⟩ := monoTupleOrderIsoFin_fin_two_two
  have mk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl; have mk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have mk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl; ext i j
  change lowerSchlaflianIdx 2 A
    ((monoTupleOrderIsoFin 2 2).symm (Fin.castOrderIso card_two_two.symm i))
    ((monoTupleOrderIsoFin 2 2).symm (Fin.castOrderIso card_two_two.symm j)) = _
  rw [lowerSchlaflianIdx_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [mk0, mk1, mk2, h0, h1, h2,
    sameHistogram_fin_two_two_iff, Function.update_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, monoTuplePair_zero, monoTuplePair_one] <;> simp (config :=
      { decide := true }) only [↓reduceIte, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Entrywise formula for `lowerSchlaflianIdx 2 A` at ordered pairs `p ≤ q` and `k ≤ l`. -/
theorem lowerSchlaflianIdx_two_entry_pair {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {p q k l : Fin n} (hpq : p ≤ q) (hkl : k ≤ l) :
    lowerSchlaflianIdx 2 A (monoTuplePair hpq) (monoTuplePair hkl) =
      (if q = l then A p k else if q = k then A p l else 0) +
        (if p = l then A q k else if p = k then A q l else 0) := by
  have hrow : ∀ r s : Fin n,
      (∑ j : Fin n, if sameHistogram ![j, s] (monoTuplePair hkl) then A r j else 0) =
        if s = l then A r k else if s = k then A r l else 0 := fun r s ↦ by
    simp_rw [sameHistogram_pair_iff _ s hkl]; by_cases hsl : s = l
    · rw [ite_eq_left hsl, ← show (if (k = k ∧ s = l) ∨ (k = l ∧ s = k) then A r k else 0) =
          A r k by simp [hsl]]
      refine Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [ite_eq_right]; rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩) <;> [exact hj rfl; exact hj hsl.symm])
        (fun h ↦ absurd (Finset.mem_univ k) h)
    · rw [ite_eq_right hsl]; by_cases hsk : s = k
      · rw [ite_eq_left hsk, ← show (if (l = k ∧ s = l) ∨ (l = l ∧ s = k) then A r l else 0) =
            A r l by simp [hsk]]
        refine Finset.sum_eq_single l (fun j _ hj ↦ by
          rw [ite_eq_right]; rintro (⟨_, h'⟩ | ⟨rfl, _⟩) <;> [exact hsl h'; exact hj rfl])
          (fun h ↦ absurd (Finset.mem_univ l) h)
      · rw [ite_eq_right hsk]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right]; rintro (⟨_, h'⟩ | ⟨_, h'⟩) <;> [exact hsl h'; exact hsk h']
  rw [lowerSchlaflianIdx_apply, Fin.sum_univ_two]
  simp only [monoTuplePair_zero, monoTuplePair_one,
    show ∀ j : Fin n, Function.update (monoTuplePair hpq).toFun 0 j = ![j, q] from
      fun j ↦ by ext m; fin_cases m <;> rfl,
    show ∀ j : Fin n, Function.update (monoTuplePair hpq).toFun 1 j = ![p, j] from
      fun j ↦ by ext m; fin_cases m <;> rfl,
    show ∀ j : Fin n, sameHistogram ![p, j] (monoTuplePair hkl) ↔
        sameHistogram ![j, p] (monoTuplePair hkl) from fun j ↦ by
      rw [sameHistogram_pair_iff p j hkl, sameHistogram_pair_iff j p hkl]; tauto]
  rw [hrow p q, hrow q p]

/-- Reindexed entrywise formula for `lowerSchlaflian 2 A` at ordered pairs `p ≤ q` and `k ≤ l`. -/
theorem lowerSchlaflian_two_entry_pair {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {p q k l : Fin n} (hpq : p ≤ q) (hkl : k ≤ l) :
    lowerSchlaflian 2 A (monoTupleOrderIsoFin n 2 (monoTuplePair hpq))
        (monoTupleOrderIsoFin n 2 (monoTuplePair hkl)) =
      (if q = l then A p k else if q = k then A p l else 0) +
        (if p = l then A q k else if p = k then A q l else 0) := by
  rw [lowerSchlaflian_apply, lowerSchlaflianIdx_two_entry_pair]

/-- Symmetric matrix-ODE identity: `L_2(A) s_2(X) = s_2(A X + X Aᵀ)` for symmetric `X`. -/
theorem lowerSchlaflianIdx_two_mulVec_symm {R : Type*} [CommRing R] {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) R) (hX : X.IsSymm) {p q : Fin n} (hpq : p ≤ q) :
    (lowerSchlaflianIdx 2 A *ᵥ (fun α : MonoTuple n 2 ↦ X (α 0) (α 1))) (monoTuplePair hpq) =
      (A * X + X * Aᵀ) p q := by
  have hXsort : ∀ a b : Fin n, X ((sortMonoTuple ![a, b]) 0) ((sortMonoTuple ![a, b]) 1) = X a b :=
    fun a b ↦ by by_cases hab : a ≤ b
                 · rw [sortMonoTuple_pair_le hab]; rfl
                 · rw [sortMonoTuple_pair_swap (lt_of_not_ge hab).le]
                   exact congrFun (congrFun hX a) b
  have hsum_pair : ∀ (r : R) (a b : Fin n),
      (∑ β : MonoTuple n 2, (if sameHistogram ![a, b] β then r else 0) * X (β 0) (β 1)) =
        r * X a b := fun r a b ↦ by
    rw [← show (if sameHistogram ![a, b] (sortMonoTuple ![a, b]) then r else 0) *
        X ((sortMonoTuple ![a, b]) 0) ((sortMonoTuple ![a, b]) 1) = r * X a b by
      rw [ite_eq_left (sameHistogram_sortMonoTuple ![a, b]), hXsort]]
    refine Finset.sum_eq_single (sortMonoTuple ![a, b]) (fun β _ hβ ↦ by
      rw [ite_eq_right (mt (sameHistogram_iff_eq_sortMonoTuple _ _).1 hβ), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [Matrix.mulVec, dotProduct]; simp only [lowerSchlaflianIdx_apply, Finset.sum_mul,
    Fin.sum_univ_two, add_mul, Finset.sum_add_distrib]
  have h0 : (∑ β : MonoTuple n 2, ∑ j : Fin n,
      (if sameHistogram (Function.update (monoTuplePair hpq).toFun 0 j) β then A p j else 0) *
      X (β 0) (β 1)) = ∑ j : Fin n, A p j * X j q := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Function.update (monoTuplePair hpq).toFun 0 j = ![j, q] by ext m; fin_cases m <;> rfl]
    exact hsum_pair (A p j) j q
  have h1 : (∑ β : MonoTuple n 2, ∑ j : Fin n,
      (if sameHistogram (Function.update (monoTuplePair hpq).toFun 1 j) β then A q j else 0) *
      X (β 0) (β 1)) = ∑ j : Fin n, X p j * Aᵀ j q := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Function.update (monoTuplePair hpq).toFun 1 j = ![p, j] by ext m; fin_cases m <;> rfl,
      hsum_pair (A q j) p j, Matrix.transpose_apply, mul_comm]
  simp only [monoTuplePair_zero, monoTuplePair_one]
  rw [h0, h1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]

/-- Symmetric matrix-ODE identity (reindexed form). -/
theorem lowerSchlaflian_two_mulVec_symm {R : Type*} [CommRing R] {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) R) (hX : X.IsSymm) {p q : Fin n} (hpq : p ≤ q) :
    (lowerSchlaflian 2 A *ᵥ
      (fun i : Fin ((n + 2 - 1).choose 2) ↦
        X ((monoTupleOrderIsoFin n 2).symm i 0) ((monoTupleOrderIsoFin n 2).symm i 1)))
      (monoTupleOrderIsoFin n 2 (monoTuplePair hpq)) = (A * X + X * Aᵀ) p q := by
  let e := monoTupleOrderIsoFin n 2; rw [← lowerSchlaflianIdx_two_mulVec_symm A X hX hpq]
  simp only [Matrix.mulVec, dotProduct]; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  change lowerSchlaflian 2 A (e (monoTuplePair hpq)) (e β) * X (e.symm (e β) 0) (e.symm (e β) 1) =
    lowerSchlaflianIdx 2 A (monoTuplePair hpq) β * X (β 0) (β 1)
  rw [lowerSchlaflian_apply, e.symm_apply_apply]

private lemma hasDerivAt_const_mul_matrix_mul_const {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {m : Type*} [Fintype m] {C₁ C₂ : Matrix m m 𝕜}
    {f : 𝕜 → Matrix m m 𝕜} {f' : Matrix m m 𝕜} {t₀ : 𝕜} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ C₁ * f t * C₂) (C₁ * f' * C₂) t₀ := by
  refine matrix_hasDerivAt_of_entrywise_field fun i j ↦ ?_
  rw [show (fun t ↦ (C₁ * f t * C₂) i j) = fun t ↦ ∑ k : m, ∑ l : m, C₁ i k * f t k l * C₂ l j
    from funext fun t ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]]
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
    ((matrix_hasDerivAt_entrywise_field hf k l).const_mul (C₁ i k)).mul_const
      (C₂ l j)).congr_deriv ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]

/-- Left-invertibility of `upperSchlaflian p B` for invertible `B : Matrix (Fin n) (Fin n) ℂ`. -/
theorem upperSchlaflian_inv_mul_self {n p : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B) :
    upperSchlaflian p B⁻¹ * upperSchlaflian p B = 1 := by
  rw [← upperSchlaflian_mul, Matrix.nonsing_inv_mul B (Matrix.isUnit_iff_isUnit_det B |>.1 hB),
    upperSchlaflian_one]
/-- Right-invertibility of `upperSchlaflian p B` for invertible `B : Matrix (Fin n) (Fin n) ℂ`. -/
theorem upperSchlaflian_mul_inv_self {n p : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B) :
    upperSchlaflian p B * upperSchlaflian p B⁻¹ = 1 := by
  rw [← upperSchlaflian_mul, Matrix.mul_nonsing_inv B (Matrix.isUnit_iff_isUnit_det B |>.1 hB),
    upperSchlaflian_one]
/-- Inverse of `upperSchlaflian p B` equals `upperSchlaflian p B⁻¹` for invertible complex `B`. -/
theorem inv_upperSchlaflian {n p : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B) :
    (upperSchlaflian p B)⁻¹ = upperSchlaflian p B⁻¹ :=
  Matrix.inv_eq_right_inv (upperSchlaflian_mul_inv_self (p := p) hB)

/-- Conjugation covariance of `lowerSchlaflian` under similarity by invertible `B` over `ℂ`. -/
theorem lowerSchlaflian_conj {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B) :
    (upperSchlaflian p B)⁻¹ * lowerSchlaflian p A * upperSchlaflian p B =
      lowerSchlaflian p (B⁻¹ * A * B) := by
  rw [inv_upperSchlaflian hB]
  have h1 := hasDerivAt_const_mul_matrix_mul_const
    (C₁ := upperSchlaflian p B⁻¹) (C₂ := upperSchlaflian p B)
    (hasDerivAt_upperSchlaflian_one_add_complex (p := p) A)
  rw [show (fun t : ℂ ↦ upperSchlaflian p B⁻¹ * upperSchlaflian p (1 + t • A) *
        upperSchlaflian p B) = fun t : ℂ ↦ upperSchlaflian p (1 + t • (B⁻¹ * A * B)) from
      funext fun t ↦ by rw [← upperSchlaflian_mul, ← upperSchlaflian_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul B
          (Matrix.isUnit_iff_isUnit_det B |>.1 hB), Matrix.mul_smul, Matrix.smul_mul]] at h1
  exact matrix_hasDerivAt_unique_field h1
    (hasDerivAt_upperSchlaflian_one_add_complex (p := p) (B⁻¹ * A * B))

/-- Unitary conjugation covariance of `lowerSchlaflian` over `ℂ`. -/
theorem lowerSchlaflian_conj_unitary {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    upperSchlaflian p (star U) * lowerSchlaflian p A * upperSchlaflian p U =
      lowerSchlaflian p (star U * A * U) := by
  have hU_unit : IsUnit U := ⟨⟨U, star U, Matrix.mem_unitaryGroup_iff.1 hU,
    Unitary.star_mul_self_of_mem hU⟩, rfl⟩
  have h := lowerSchlaflian_conj (p := p) A hU_unit
  rwa [inv_upperSchlaflian hU_unit, Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 hU)] at h

private lemma forall_le_update_of_le {n p : ℕ} (α : MonoTuple n p) (k₀ : Fin p) {j : Fin n}
    (hle : α k₀ ≤ j) (k : Fin p) : α k ≤ Function.update α.toFun k₀ j k := by
  by_cases hk : k = k₀ <;> [subst hk; rw [Function.update_of_ne hk]]; simp [hle]

/-- If `T` is upper triangular, then `lowerSchlaflianIdx p T` is upper triangular. -/
theorem lowerSchlaflianIdx_isUpperTriangular {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (lowerSchlaflianIdx p T).IsUpperTriangular := fun α β hβα ↦ by
  rw [lowerSchlaflianIdx_apply]
  refine Finset.sum_eq_zero fun k₀ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hhist : sameHistogram (Function.update α.toFun k₀ j) β
  · rw [ite_eq_left hhist]; by_cases hle : α k₀ ≤ j
    · exact absurd (MonoTuple.le_of_forall_le
        (forall_le_of_sameHistogram_of_forall_le α β hhist (forall_le_update_of_le α k₀ hle)))
        (not_le_of_gt (show β < α from hβα))
    · exact hT (lt_of_not_ge hle)
  · rw [ite_eq_right hhist]

/-- Diagonal entries of `lowerSchlaflianIdx p T` when `T` is upper triangular. -/
theorem lowerSchlaflianIdx_isUpperTriangular_diag {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (α : MonoTuple n p) :
    lowerSchlaflianIdx p T α α = ∑ k : Fin p, T (α k) (α k) := by
  rw [lowerSchlaflianIdx_apply]; refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [← show (if sameHistogram (Function.update α.toFun k₀ (α k₀)) α
        then T (α k₀) (α k₀) else 0) = T (α k₀) (α k₀) from
      ite_eq_left (by rw [Function.update_eq_self]; exact fun _ ↦ rfl)]
  refine Finset.sum_eq_single (α k₀) (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  by_cases hhist : sameHistogram (Function.update α.toFun k₀ j) α
  · rw [ite_eq_left hhist]; by_cases hle : α k₀ ≤ j
    · have hj' := congrFun (eq_of_sameHistogram_self_of_forall_le α hhist
        (forall_le_update_of_le α k₀ hle)) k₀
      simp only [Function.update_self] at hj'; exact absurd hj' hj
    · exact hT (lt_of_not_ge hle)
  · rw [ite_eq_right hhist]

/-- Sum-of-multiplicities form: `∑ k, lam (α k) = ∑ i, (monoExpCount α i : R) * lam i`. -/
theorem sum_diag_monoTuple_eq_sum_monoExpCount {R : Type*} [CommRing R] {n p : ℕ}
    (lam : Fin n → R) (α : MonoTuple n p) :
    (∑ k : Fin p, lam (α k)) = ∑ i : Fin n, (monoExpCount α i : R) * lam i := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := α.toFun)
    (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ lam (α k))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_congr rfl fun k hk ↦ by
    rw [(Finset.mem_filter.1 hk).2], Finset.sum_const, nsmul_eq_mul, monoExpCount]

/-- If `T` is upper triangular, then `lowerSchlaflian p T` is upper triangular. -/
theorem lowerSchlaflian_isUpperTriangular {R : Type*} [CommRing R] {p n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (lowerSchlaflian p T).IsUpperTriangular := fun _ _ hji ↦
  lowerSchlaflianIdx_isUpperTriangular hT ((monoTupleOrderIsoFin n p).symm.strictMono hji)

/-- **Schur spectral polynomial formula for `lowerSchlaflian`**. -/
theorem charpoly_lowerSchlaflian_eq_prod_of_schur {n p : ℕ} {A U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hT : (star U * A * U).IsUpperTriangular) :
    (lowerSchlaflian p A).charpoly =
      ∏ α : MonoTuple n p, (X - C (∑ k : Fin p, (star U * A * U) (α k) (α k))) := by
  have hU_mul : upperSchlaflian p U * upperSchlaflian p (star U) = 1 := by
    rw [← upperSchlaflian_mul, Matrix.mem_unitaryGroup_iff.1 hU, upperSchlaflian_one]
  rw [← show (upperSchlaflian p (star U) * lowerSchlaflian p A * upperSchlaflian p U).charpoly =
        (lowerSchlaflian p A).charpoly by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul],
    lowerSchlaflian_conj_unitary (p := p) A hU, lowerSchlaflian_def, Matrix.charpoly_reindex,
    Matrix.charpoly_of_isUpperTriangular _ (lowerSchlaflianIdx_isUpperTriangular hT)]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [lowerSchlaflianIdx_isUpperTriangular_diag hT α]

/-- **Complexified characteristic polynomial of `lowerSchlaflian p A` for real `A`**. -/
theorem charpoly_lowerSchlaflian_real_eq_prod {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map (algebraMap ℝ ℂ) * U).IsUpperTriangular) :
    let lam : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
    (lowerSchlaflian p A).charpoly.map (algebraMap ℝ ℂ) =
      ∏ α : MonoTuple n p, (X - C (∑ k : Fin p, lam (α k))) := by
  rw [← Matrix.charpoly_map, lowerSchlaflian_map]
  exact charpoly_lowerSchlaflian_eq_prod_of_schur hU hT

/-- **Complex eigenvalue multiset of `lowerSchlaflian p A` for real `A`**. -/
theorem roots_charpoly_lowerSchlaflian_real {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map (algebraMap ℝ ℂ) * U).IsUpperTriangular) :
    let lam : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
    ((lowerSchlaflian p A).charpoly.map (algebraMap ℝ ℂ)).roots =
      Finset.univ.val.map fun α : MonoTuple n p ↦ ∑ k : Fin p, lam (α k) := by
  intro lam; rw [charpoly_lowerSchlaflian_real_eq_prod A hU hT]
  rw [show (∏ α : MonoTuple n p, (X - C (∑ k : Fin p, lam (α k)))) =
      ((Finset.univ.val.map fun α : MonoTuple n p ↦ ∑ k : Fin p, lam (α k)).map
        fun a ↦ X - C a).prod by rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- Existential form of `roots_charpoly_lowerSchlaflian_real`. -/
theorem exists_roots_charpoly_lowerSchlaflian_real {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      ((lowerSchlaflian p A).charpoly.map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map fun α : MonoTuple n p ↦ ∑ k : Fin p, lam (α k) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map (algebraMap ℝ ℂ))
  exact ⟨fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i, by rw [← Matrix.charpoly_map]; exact
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    roots_charpoly_lowerSchlaflian_real A hU hT⟩

/-- Characterization of complex eigenvalues of `lowerSchlaflian p A` for real `A`. -/
theorem aeval_charpoly_lowerSchlaflian_eq_zero_iff {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : ℂ) : aeval w (lowerSchlaflian p A).charpoly = 0 ↔
      ∃ (lam : Fin n → ℂ) (_ : (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam)
        (α : MonoTuple n p), w = ∑ k : Fin p, lam (α k) := by
  obtain ⟨lam, hA_roots, hL_roots⟩ := exists_roots_charpoly_lowerSchlaflian_real (p := p) A
  have hmem : aeval w (lowerSchlaflian p A).charpoly = 0 ↔
      ∃ α : MonoTuple n p, ∑ k : Fin p, lam (α k) = w := by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots
      ((Matrix.charpoly_monic (lowerSchlaflian p A)).map (algebraMap ℝ ℂ)).ne_zero, hL_roots,
      Multiset.mem_map]; simp only [Finset.mem_val, Finset.mem_univ, true_and]
  refine ⟨fun hw ↦ let ⟨α, hα⟩ := hmem.1 hw; ⟨lam, hA_roots, α, hα.symm⟩, ?_⟩
  rintro ⟨lam', hA', α, rfl⟩
  have hex : ∀ k : Fin p, ∃ j : Fin n, lam j = lam' (α k) := fun k ↦ by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 (show lam' (α k) ∈ Finset.univ.val.map lam by
      rw [← hA_roots, hA']
      exact Multiset.mem_map.2 ⟨α k, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩)
    exact ⟨j, hj⟩
  let σ : Fin p → Fin n := fun k ↦ Classical.choose (hex k); refine hmem.2 ⟨sortMonoTuple σ, ?_⟩
  rw [show (∑ k : Fin p, lam ((sortMonoTuple σ) k)) = ∑ k : Fin p, lam (σ k) from
    Fintype.sum_equiv (Tuple.sort σ) _ _ fun _ ↦ rfl]
  exact Finset.sum_congr rfl fun k _ ↦ Classical.choose_spec (hex k)

end LowerSchlaflian

/-! ### 4. Lie-group/Lie-algebra representations, Prop. prop:lower, and witnesses -/

section PropLower

/-- The upper Schläflian group representation `g ↦ U_p(g)` on `GL (Fin n) ℝ`. -/
@[expose] def upperSchlaflianGroupRep (n p : ℕ) :
    GL (Fin n) ℝ →* GL (Fin ((n + p - 1).choose p)) ℝ where
  toFun g :=
    { val := upperSchlaflian p (g : Matrix (Fin n) (Fin n) ℝ)
      inv := upperSchlaflian p ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      val_inv := by rw [← upperSchlaflian_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
                    simp
      inv_val := by rw [← upperSchlaflian_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
                    simp }
  map_one' := Units.ext <| by simp
  map_mul' g h := Units.ext <|
    upperSchlaflian_mul p (g : Matrix (Fin n) (Fin n) ℝ) (h : Matrix (Fin n) (Fin n) ℝ)

/-- Underlying matrix of `upperSchlaflianGroupRep n p g` is `upperSchlaflian p g`. -/
@[simp, grind =] theorem upperSchlaflianGroupRep_apply_val (n p : ℕ) (g : GL (Fin n) ℝ) :
    ((upperSchlaflianGroupRep n p g : GL (Fin ((n + p - 1).choose p)) ℝ) :
      Matrix (Fin ((n + p - 1).choose p)) (Fin ((n + p - 1).choose p)) ℝ) =
      upperSchlaflian p (g : Matrix (Fin n) (Fin n) ℝ) := rfl

private lemma continuous_upperSchlaflian {n p : ℕ} :
    Continuous (upperSchlaflian (R := ℝ) p (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_; simp_rw [upperSchlaflian_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, upperSchlaflianIdx_apply]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun k _ ↦
    continuous_apply_apply _ _

/-- Continuity of the group representation `upperSchlaflianGroupRep n p`. -/
theorem upperSchlaflianGroupRep_continuous (n p : ℕ) : Continuous (upperSchlaflianGroupRep n p) :=
  Units.continuous_iff.mpr ⟨continuous_upperSchlaflian.comp Units.continuous_val,
    continuous_upperSchlaflian.comp Units.continuous_coe_inv⟩

/-- Differentiating `upperSchlaflianGroupRep n p` yields `lowerSchlaflian p`. -/
theorem lieRepOfGroupRep_upperSchlaflianGroupRep (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    lieRepOfGroupRep (upperSchlaflianGroupRep n p) (upperSchlaflianGroupRep_continuous n p) A =
      lowerSchlaflian p A := lieRepOfGroupRep_eq_of_hasDerivAt _ _ <| by
  rw [show (fun t : ℝ ↦ ((upperSchlaflianGroupRep n p (expGL (t • A)) : GL _ ℝ) : Matrix _ _ ℝ)) =
      fun t : ℝ ↦ upperSchlaflian p (NormedSpace.exp (t • A)) from funext fun t ↦ by
    rw [upperSchlaflianGroupRep_apply_val, expGL_val]]; exact hasDerivAt_upperSchlaflian_exp A

/-- The lower Schläflian map `A ↦ L_p(A)` is a Lie algebra representation for every `n, p : ℕ`. -/
theorem lowerSchlaflian_isLieAlgebraRep (n p : ℕ) :
    IsLieAlgebraRep (lowerSchlaflianLinearMap n p) := by
  have hrep := isLieAlgebraRep_iff.1 <| isLieAlgebraRep_of_lieHom
    (lieRepOfGroupRep (upperSchlaflianGroupRep n p) (upperSchlaflianGroupRep_continuous n p))
  rw [isLieAlgebraRep_iff]; intro A B; simp only [lowerSchlaflianLinearMap_apply]
  simp_rw [← lieRepOfGroupRep_upperSchlaflianGroupRep n p]; exact hrep A B

private lemma det_lowerSchlaflian_eq_prod_of_schur {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map (algebraMap ℝ ℂ) * U).IsUpperTriangular) :
    algebraMap ℝ ℂ (lowerSchlaflian p A).det =
      ∏ α : MonoTuple n p, ∑ k : Fin p, (star U * A.map (algebraMap ℝ ℂ) * U) (α k) (α k) := by
  rw [RingHom.map_det]; change ((lowerSchlaflian p A).map (algebraMap ℝ ℂ)).det = _
  rw [lowerSchlaflian_map]
  have hU_mul : upperSchlaflian p (star U) * upperSchlaflian p U = 1 := by
    rw [← upperSchlaflian_mul, Unitary.star_mul_self_of_mem hU, upperSchlaflian_one]
  rw [← show (upperSchlaflian p (star U) * lowerSchlaflian p (A.map (algebraMap ℝ ℂ)) *
        upperSchlaflian p U).det = (lowerSchlaflian p (A.map (algebraMap ℝ ℂ))).det by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul, Matrix.det_one,
        one_mul], lowerSchlaflian_conj_unitary (p := p) (A.map (algebraMap ℝ ℂ)) hU,
    lowerSchlaflian_def, Matrix.det_reindex_self,
    Matrix.det_of_isUpperTriangular (lowerSchlaflianIdx_isUpperTriangular hT)]
  exact Finset.prod_congr rfl fun α _ ↦ lowerSchlaflianIdx_isUpperTriangular_diag hT α

private lemma schur_eigen_iff_mem_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map (algebraMap ℝ ℂ) * U).IsUpperTriangular) (w : ℂ) :
    aeval w A.charpoly = 0 ↔ ∃ i : Fin n, (star U * A.map (algebraMap ℝ ℂ) * U) i i = w := by
  rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero, show (A.charpoly.map
      (algebraMap ℝ ℂ)).roots = Finset.univ.val.map fun i ↦
        (star U * A.map (algebraMap ℝ ℂ) * U) i i by rw [← Matrix.charpoly_map]; exact
      Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.mem_map]; simp only [Finset.mem_val, Finset.mem_univ, true_and]

/-- `A ↦ (lowerSchlaflian 2 A).det` is a strong guardian map for Hurwitz stability. -/
theorem det_lowerSchlaflian_two_isStrongGuardianMap (n : ℕ) :
    IsStrongGuardianMap (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (lowerSchlaflian 2 A).det) := by
  rw [isStrongGuardianMap_iff]; refine ⟨fun A hA hdet ↦ ?_, fun A ⟨z, hz, hzre⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map (algebraMap ℝ ℂ))
    let lam : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
    obtain ⟨α, _, hα⟩ := Finset.prod_eq_zero_iff.1 <| show (∏ α : MonoTuple n 2, ∑ k : Fin 2,
      lam (α k)) = 0 by rw [← det_lowerSchlaflian_eq_prod_of_schur A hU hT, hdet, map_zero]
    rw [Matrix.isHurwitzStable_iff] at hA; rw [Fin.sum_univ_two] at hα
    have hre : (lam (α 0) + lam (α 1)).re = 0 := by rw [hα, Complex.zero_re]
    rw [Complex.add_re] at hre
    linarith [hA (lam (α 0)) ((schur_eigen_iff_mem_diag A hU hT (lam (α 0))).2 ⟨α 0, rfl⟩),
      hA (lam (α 1)) ((schur_eigen_iff_mem_diag A hU hT (lam (α 1))).2 ⟨α 1, rfl⟩)]
  · obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map (algebraMap ℝ ℂ))
    let lam : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
    obtain ⟨i, hi⟩ := (schur_eigen_iff_mem_diag A hU hT z).1 hz
    obtain ⟨j, hj⟩ := (schur_eigen_iff_mem_diag A hU hT (star z)).1 (by
      change aeval (starRingEnd ℂ z) A.charpoly = 0; rw [Polynomial.aeval_conj, hz, map_zero])
    have hsum0 : z + star z = 0 := Complex.ext (by simp [hzre]) (by simp)
    obtain ⟨α, hα⟩ : ∃ α : MonoTuple n 2, ∑ k : Fin 2, lam (α k) = 0 := by
      rcases le_total i j with hij | hji
      · exact ⟨monoTuplePair hij, by
          rw [Fin.sum_univ_two, monoTuplePair_zero, monoTuplePair_one]
          dsimp only [lam]; rw [hi, hj, hsum0]⟩
      · exact ⟨monoTuplePair hji, by
          rw [Fin.sum_univ_two, monoTuplePair_zero, monoTuplePair_one]
          dsimp only [lam]; rw [hj, hi, add_comm, hsum0]⟩
    exact Complex.ofReal_eq_zero.1 <| by
      change algebraMap ℝ ℂ (lowerSchlaflian 2 A).det = 0
      rw [det_lowerSchlaflian_eq_prod_of_schur A hU hT]
      exact Finset.prod_eq_zero (Finset.mem_univ α) hα

/-- The lower Schläflian representation `A ↦ L_2(A)` is a guardian representation for all `n`. -/
theorem lowerSchlaflian_two_isGuardianRep (n : ℕ) : IsGuardianRep (lowerSchlaflianLinearMap n 2) :=
  IsGuardianRep.of_strong (lowerSchlaflian_isLieAlgebraRep n 2)
    (det_lowerSchlaflian_two_isStrongGuardianMap n)

section Witnesses
/-- Determinant of `lowerSchlaflian 2` on `![ ![-1, -1], ![1, -1] ]` is `-16`. -/
theorem det_lowerSchlaflian_two_example_hurwitz2 : (lowerSchlaflian 2
    (Matrix.of ![ ![-1, -1], ![1, -1] ] : Matrix (Fin 2) (Fin 2) ℝ)).det = -16 := by
  rw [(Matrix.det_reindex_self (Fin.castOrderIso card_two_two).toEquiv _).symm,
    lowerSchlaflian_fin_two_two, Matrix.det_fin_three]; norm_num

/-- `det (lowerSchlaflian 2 hurwitzWitness2) ≠ 0`. -/
theorem det_lowerSchlaflian_two_hurwitzWitness2_ne_zero :
    (lowerSchlaflian 2 hurwitzWitness2).det ≠ 0 :=
  (isStrongGuardianMap_iff.1 (det_lowerSchlaflian_two_isStrongGuardianMap 2)).1
    hurwitzWitness2 hurwitzWitness2_isHurwitzStable
/-- `det (lowerSchlaflian 2 imagWitness2) = 0`. -/
theorem det_lowerSchlaflian_two_imagWitness2 : (lowerSchlaflian 2 imagWitness2).det = 0 :=
  (isStrongGuardianMap_iff.1 (det_lowerSchlaflian_two_isStrongGuardianMap 2)).2
    imagWitness2 ⟨Complex.I, aeval_I_charpoly_imagWitness2, Complex.I_re⟩
/-- `det (lowerSchlaflian 2 hurwitzWitness3) ≠ 0`. -/
theorem det_lowerSchlaflian_two_hurwitzWitness3_ne_zero :
    (lowerSchlaflian 2 hurwitzWitness3).det ≠ 0 :=
  (isStrongGuardianMap_iff.1 (det_lowerSchlaflian_two_isStrongGuardianMap 3)).1
    hurwitzWitness3 hurwitzWitness3_isHurwitzStable
/-- `det (lowerSchlaflian 2 imagWitness3) = 0`. -/
theorem det_lowerSchlaflian_two_imagWitness3 : (lowerSchlaflian 2 imagWitness3).det = 0 :=
  (isStrongGuardianMap_iff.1 (det_lowerSchlaflian_two_isStrongGuardianMap 3)).2
    imagWitness3 ⟨Complex.I, aeval_I_charpoly_imagWitness3, Complex.I_re⟩

/-- Combined non-vacuity witness for `lowerSchlaflian` at `n = 2` and `n = 3`. -/
theorem exists_lowerSchlaflian_two_witnesses : IsGuardianRep (lowerSchlaflianLinearMap 2 2) ∧
    IsGuardianRep (lowerSchlaflianLinearMap 3 2) ∧ (lowerSchlaflian 2 hurwitzWitness2).det ≠ 0 ∧
      (lowerSchlaflian 2 imagWitness2).det = 0 ∧ (lowerSchlaflian 2 hurwitzWitness3).det ≠ 0 ∧
      (lowerSchlaflian 2 imagWitness3).det = 0 :=
  ⟨lowerSchlaflian_two_isGuardianRep 2, lowerSchlaflian_two_isGuardianRep 3,
    det_lowerSchlaflian_two_hurwitzWitness2_ne_zero, det_lowerSchlaflian_two_imagWitness2,
    det_lowerSchlaflian_two_hurwitzWitness3_ne_zero, det_lowerSchlaflian_two_imagWitness3⟩

end Witnesses
end PropLower
end Papers.arxiv_2509_17016
