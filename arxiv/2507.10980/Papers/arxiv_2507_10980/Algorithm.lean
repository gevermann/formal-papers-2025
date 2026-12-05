module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10980.Marginalization
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import TauCeti.RingTheory.MvPolynomial.Groebner.SPolynomialCompletion

/-!
# Section 6: Forward Ideal, Ideal Preservation, Gröbner Basis Hooks, and Refutations

Formalizes Section 6 (`\ref{sec:algorithm}`, `main.tex:870-938`) of `arXiv:2507.10980`:
- Single-step marginalization `dStep` (`d_{ε, a}^{ε^n}`), the forward ideal `forwardIdeal` (`J_p`),
  and the Section 6 algorithm invariants (`AlgorithmInvariants`) and halting condition
  (`AlgorithmHaltingCond`).
- **Sound results**:
  - **Lemma `lem:preservebasis`** (`main.tex:883-887`): if all `d_{ε, a}^{ε^n}` map a generating
    set `B` into `⟨B⟩`, then they preserve membership in `⟨B⟩`.
  - Forward-ideal closure `dStep_mem_forwardIdeal` (`main.tex:903`) and behavioral equivalence
    characterization `semMeasure_eq_iff_forwardIdeal_le_ker` (`main.tex:902`).
  - Noetherian termination `no_strictMono_ideal_chain` (`main.tex:937`, via
    Hilbert's basis theorem `MvPolynomial.isNoetherianRing`).
  - Buchberger Gröbner basis completion & normal-form ideal membership
    `groebner_completion_and_membership` (`main.tex:919, 931`, via
    `TauCeti.RingTheory.MvPolynomial.Groebner`).
  - Sharp unary-alphabet positive theorems `lem_cc2_of_subsingleton` and
    `lem_halting_of_subsingleton`, showing that Lemmas `lem:cc2` and `lem:halting` hold when
    `|Σ| ≤ 1`.
- **Refutations (`|Σ| ≥ 2`)**:
  - Concrete 4-state, 2-letter automaton `refutationAutomaton : PKAAutomaton (Fin 2) (Fin 4)` with
    public non-vacuity witness `refutationAutomaton_nonvacuous`.
  - **`lem_cc2_refuted`**: refutes Lemma `lem:cc2` (`main.tex:875-878`).
  - **`lem_halting_refuted`**: refutes Lemma `lem:halting` (`main.tex:905-908`).
  - **`algorithm_soundness_refuted`**: refutes soundness of the Section 6 decision procedure
    (`main.tex:914-938`): for every monomial order `mOrd`, the stage-0 basis `B₀ = {s₁ - s₂}`
    satisfies all four invariants (including `mOrd.IsGroebnerBasis B₀ (Ideal.span B₀)`) and the
    halting condition `∀ a n, ∀ b ∈ B₀, d_{ε, a}^{ε^n}(b) ∈ ⟨B₀⟩`, yet `⟦δ_{s₁}⟧ ≠ ⟦δ_{s₂}⟧`.
-/

open MeasureTheory

public section

namespace Papers.arxiv_2507_10980

/-! ## Single-Step Marginalization, Forward Ideal, and Section 6 Algorithm Invariants -/

namespace PKAAutomaton

variable {Γ S : Type*}

/-- Single-step marginalization `d_{ε, a}^{ε^n} : ℝ[S] → ℝ[S]` (`main.tex:877`). -/
noncomputable def dStep [Fintype Γ] (A : PKAAutomaton Γ S) (a : Γ) (n : ℕ)
    (p : MvPolynomial S ℝ) : MvPolynomial S ℝ :=
  A.dTreeAt FiniteTree.singletonOne (FreeMonoid.of a) (Finsupp.single 1 n) p

/-- The forward ideal `J_p = ⟨{ d_{T, x}^m(p) | T finite tree, x ∈ ∂T, m ∈ monom[T · ε] }⟩`
(`main.tex:900`). -/
noncomputable def forwardIdeal [Fintype Γ] (A : PKAAutomaton Γ S) (p : MvPolynomial S ℝ) :
    Ideal (MvPolynomial S ℝ) :=
  Ideal.span
    { q : MvPolynomial S ℝ |
      ∃ (T : FiniteTree Γ) (x : FreeMonoid Γ) (_ : x ∈ T.boundary) (m : FreeMonoid Γ →₀ ℕ),
        (∀ w ∈ m.support, w ∈ T.carrier) ∧ q = A.dTreeAt T x m p }

/-- The four stage invariants of the Section 6 algorithm (`main.tex:915-924`) for a seed `p`,
a monomial order `mOrd` on `S`, and a candidate basis `B ⊆ ℝ[S]`. -/
def AlgorithmInvariants [Fintype Γ] (A : PKAAutomaton Γ S) (mOrd : MonomialOrder S)
    (p : MvPolynomial S ℝ) (B : Set (MvPolynomial S ℝ)) : Prop :=
  p ∈ Ideal.span B ∧
    mOrd.IsGroebnerBasis B (Ideal.span B) ∧
    B ⊆ (A.forwardIdeal p : Set (MvPolynomial S ℝ)) ∧
    B ⊆ (RingHom.ker (onePoly S).toRingHom : Set (MvPolynomial S ℝ))

/-- The Section 6 halting condition (`main.tex:933`): all single-step marginalizations of basis
elements lie in `⟨B⟩`. -/
def AlgorithmHaltingCond [Fintype Γ] (A : PKAAutomaton Γ S) (B : Set (MvPolynomial S ℝ)) : Prop :=
  ∀ (a : Γ) (n : ℕ) (b : MvPolynomial S ℝ), b ∈ B → A.dStep a n b ∈ Ideal.span B

/-- `A.structTree FiniteTree.singletonOne = A.structHom`. -/
theorem structTree_singletonOne [Fintype Γ] (A : PKAAutomaton Γ S) :
    A.structTree FiniteTree.singletonOne = A.structHom := by
  have h1 : (1 : FreeMonoid Γ) ∈ (FiniteTree.empty : FiniteTree Γ).boundary := by
    simp [FiniteTree.boundary_empty]
  have heq : (FiniteTree.empty : FiniteTree Γ).insert 1 h1 = FiniteTree.singletonOne := by
    ext w
    simp [FiniteTree.mem_insert_iff]
  rw [← heq, A.structTree_insert FiniteTree.empty h1, A.structTree_empty, AlgHom.comp_id]
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp
  · have hw : w = 1 * w := (one_mul w).symm
    conv_lhs => rw [hw]
    rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton 1) _ rfl w s]
    simp

/-- `A.dTreeAt FiniteTree.empty 1 0 p = p` (`main.tex:925`). -/
theorem dTreeAt_empty [Fintype Γ] (A : PKAAutomaton Γ S) (p : MvPolynomial S ℝ) :
    A.dTreeAt FiniteTree.empty 1 0 p = p := by
  classical
  have hd : A.dTree FiniteTree.empty 0 p =
      MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s)) p := by
    rw [A.dTree_eq_coeff, A.structTree_empty, AlgHom.id_apply]
    have hcomp : (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)).toAlgHom.comp
        (embedPoly Γ S) =
        (IsScalarTower.toAlgHom ℝ (MvPolynomial (FreeMonoid Γ × S) ℝ)
          (MvPolynomial (FreeMonoid Γ) (MvPolynomial (FreeMonoid Γ × S) ℝ))).comp
          (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp
    have hval := DFunLike.congr_fun hcomp p
    change ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)).toAlgHom.comp
      (embedPoly Γ S) p).coeff 0 = _
    rw [hval]
    change (MvPolynomial.C (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s)) p) :
      MvPolynomial (FreeMonoid Γ) (MvPolynomial (FreeMonoid Γ × S) ℝ)).coeff 0 = _
    simp
  rw [A.dTreeAt_eq_aeval, hd]
  change ((MvPolynomial.aeval _).comp (MvPolynomial.rename _)) p = (AlgHom.id ℝ _) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro s
  simp

/-- Every seed `p` lies in its own forward ideal `J_p` (`main.tex:925`). -/
theorem self_mem_forwardIdeal [Fintype Γ] (A : PKAAutomaton Γ S) (p : MvPolynomial S ℝ) :
    p ∈ A.forwardIdeal p := by
  refine Ideal.subset_span ?_
  refine ⟨FiniteTree.empty, 1, by simp [FiniteTree.boundary_empty], 0, by simp, ?_⟩
  exact (A.dTreeAt_empty p).symm

/-- Linearity of `dStep`. -/
theorem dStep_linear [Fintype Γ] (A : PKAAutomaton Γ S) (a : Γ) (n : ℕ)
    (c₁ c₂ : ℝ) (p q : MvPolynomial S ℝ) :
    A.dStep a n (c₁ • p + c₂ • q) = c₁ • A.dStep a n p + c₂ • A.dStep a n q :=
  A.lem_dna_dTreeAt_linear FiniteTree.singletonOne (FreeMonoid.of a) (Finsupp.single 1 n) c₁ c₂ p q

/-- Product rule for `dStep` (`main.tex:893`):
`d_{ε, a}^{ε^n}(p * q) = ∑_{k + ℓ = n} d_{ε, a}^{ε^k}(p) * d_{ε, a}^{ε^ℓ}(q)`. -/
theorem dStep_mul [Fintype Γ] (A : PKAAutomaton Γ S) (a : Γ) (n : ℕ)
    (p q : MvPolynomial S ℝ) :
    A.dStep a n (p * q) =
      ∑ kl ∈ Finset.antidiagonal n, A.dStep a kl.1 p * A.dStep a kl.2 q := by
  classical
  unfold dStep
  rw [A.lem_dna_dTreeAt_mul FiniteTree.singletonOne (FreeMonoid.of a) (Finsupp.single 1 n) p q,
    Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

/-- **Lemma `lem:preservebasis` (`main.tex:883-887`)**:
if `I = Ideal.span B` and `d_{ε, a}^{ε^n}(b) ∈ I` for all `n ≥ 0` and `b ∈ B`, then
`d_{ε, a}^{ε^n}(p) ∈ I` for all `n ≥ 0` and all `p ∈ I`. -/
theorem lem_preservebasis [Fintype Γ] (A : PKAAutomaton Γ S) (B : Set (MvPolynomial S ℝ)) (a : Γ)
    (hB : ∀ (n : ℕ) (b : MvPolynomial S ℝ), b ∈ B → A.dStep a n b ∈ Ideal.span B) :
    ∀ (n : ℕ) (p : MvPolynomial S ℝ), p ∈ Ideal.span B → A.dStep a n p ∈ Ideal.span B := by
  intro n p hp
  revert n
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro b hb n
    exact hB n b hb
  · intro n
    have h0 : A.dStep a n 0 = 0 := by
      have h := A.dStep_linear a n 0 0 0 0
      simpa using h
    rw [h0]
    exact Ideal.zero_mem _
  · intro x y _ _ ihx ihy n
    have h := A.dStep_linear a n 1 1 x y
    simp only [one_smul] at h
    rw [h]
    exact Ideal.add_mem _ (ihx n) (ihy n)
  · intro r x _ ihx n
    change A.dStep a n (r * x) ∈ Ideal.span B
    rw [A.dStep_mul a n r x]
    exact Ideal.sum_mem _ fun kl _ ↦ Ideal.mul_mem_left _ _ (ihx kl.2)

/-- Forward ideal closure under `dStep` (`main.tex:903`):
`p ∈ J_seed → d_{ε, a}^{ε^n}(p) ∈ J_seed`. -/
theorem dStep_mem_forwardIdeal [Fintype Γ] (A : PKAAutomaton Γ S) (seed : MvPolynomial S ℝ)
    (a : Γ) (n : ℕ) {q : MvPolynomial S ℝ} (hq : q ∈ A.forwardIdeal seed) :
    A.dStep a n q ∈ A.forwardIdeal seed := by
  classical
  refine A.lem_preservebasis _ a (fun k b hb ↦ ?_) n q hq
  rcases hb with ⟨T, x, hx, m, hm, rfl⟩
  have ha : FreeMonoid.of a ∈ (FiniteTree.singletonOne : FiniteTree Γ).boundary := by
    rw [FiniteTree.mem_boundary_singletonOne_iff]
    exact ⟨a, rfl⟩
  have hxa : x * FreeMonoid.of a ∈ (T.graft x FiniteTree.singletonOne hx).boundary :=
    (FiniteTree.mem_boundary_graft_iff T FiniteTree.singletonOne hx (x * FreeMonoid.of a)).mpr
      (Or.inr ⟨FreeMonoid.of a, ha, rfl⟩)
  have h1_supp : ∀ w ∈ (Finsupp.single (1 : FreeMonoid Γ) k).support,
      w ∈ (FiniteTree.singletonOne : FiniteTree Γ).carrier := by
    intro w hw
    have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hw1
    simp
  have hcc := A.lem_cc T FiniteTree.singletonOne hx ha hm h1_supp seed
  refine Ideal.subset_span ⟨T.graft x FiniteTree.singletonOne hx, x * FreeMonoid.of a, hxa,
    monomShift x (Finsupp.single 1 k) + m, ?_, hcc.symm⟩
  intro w hw
  have hmem := Finsupp.support_add hw
  rw [Finset.mem_union] at hmem
  rw [FiniteTree.mem_graft_iff]
  rcases hmem with h1 | h2
  · obtain ⟨u, hu, rfl⟩ := (mem_support_monomShift_iff x _ w).mp h1
    exact Or.inr ⟨u, h1_supp u hu, rfl⟩
  · exact Or.inl (hm w h2)

/-- Reformulation of Theorem `thm:necandsuf` via the forward ideal (`main.tex:902`):
`⟦μ⟧ = ⟦ν⟧ ↔ J_{φ_S^{-1}(μ - ν)} ≤ ker 𝟏`. -/
theorem semMeasure_eq_iff_forwardIdeal_le_ker [Fintype Γ] [Nonempty Γ] [Fintype S]
    (A : PKAAutomaton Γ S) (μ ν : FiniteSupportSignedMeasure S) :
    A.semMeasure μ = A.semMeasure ν ↔
      A.forwardIdeal ((FiniteSupportSignedMeasure.phiEquiv S).symm (μ - ν)) ≤
        RingHom.ker (onePoly S).toRingHom := by
  rw [A.thm_necandsuf μ ν, forwardIdeal, Ideal.span_le]
  constructor
  · rintro h q ⟨T, x, hx, m, hm, rfl⟩
    exact h T x hx m hm
  · intro h T x hx m hm
    exact h ⟨T, x, hx, m, hm, rfl⟩

end PKAAutomaton

/-! ## Hilbert Noetherianity and TauCeti Gröbner Basis Hooks (`main.tex:919, 931, 937`) -/

/-- **Noetherian termination (`main.tex:937`)**: for finite `S`, `ℝ[S]` admits no infinite
strictly ascending chain of ideals (via Hilbert's basis theorem `MvPolynomial.isNoetherianRing`). -/
theorem no_strictMono_ideal_chain {S : Type*} [Finite S] :
    ¬ ∃ f : ℕ → Ideal (MvPolynomial S ℝ), StrictMono f := by
  have hNoeth : IsNoetherianRing (MvPolynomial S ℝ) := inferInstance
  rintro ⟨f, hf⟩
  have hstab := monotone_stabilizes_iff_noetherian.mpr hNoeth ⟨f, hf.monotone⟩
  obtain ⟨n, hn⟩ := hstab
  have heq : f n = f (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hlt : f n < f (n + 1) := hf (Nat.lt_succ_self n)
  exact ne_of_lt hlt heq

/-- **Gröbner basis completion and ideal membership (`main.tex:919, 931`)**, reusing
`TauCeti.RingTheory.MvPolynomial.Groebner.{Basic,NormalForm,SPolynomialCompletion}`:
every finite generating set `G ⊆ ℝ[S]` completes to a finite Gröbner basis `H ⊇ G` of `⟨G⟩`
whose normal form decides membership `f ∈ ⟨G⟩ ↔ normalForm f = 0`. -/
theorem groebner_completion_and_membership {S : Type*} [Finite S]
    (mOrd : MonomialOrder S) (G : Finset (MvPolynomial S ℝ)) :
    ∃ (H : Finset (MvPolynomial S ℝ))
      (hH : mOrd.IsGroebnerBasis (H : Set (MvPolynomial S ℝ))
        (Ideal.span (G : Set (MvPolynomial S ℝ)))),
      G ⊆ H ∧
      ∀ (hU : ∀ g ∈ (H : Set (MvPolynomial S ℝ)), g ≠ 0 → IsUnit (mOrd.leadingCoeff g))
        (f : MvPolynomial S ℝ),
        hH.normalForm hU f = 0 ↔ f ∈ Ideal.span (G : Set (MvPolynomial S ℝ)) := by
  obtain ⟨H, _, hGH, hH⟩ := mOrd.exists_sPolynomialStep_completion G
  exact ⟨H, hH, hGH, fun hU f ↦ hH.normalForm_eq_zero_iff hU⟩

/-- Every singleton `{p}` in `MvPolynomial S ℝ` is a Gröbner basis of `Ideal.span {p}` for every
monomial order `mOrd` (`main.tex:925`, via Buchberger's criterion in `TauCeti`). -/
theorem singleton_isGroebnerBasis {S : Type*} (mOrd : MonomialOrder S) (p : MvPolynomial S ℝ) :
    mOrd.IsGroebnerBasis ({p} : Set (MvPolynomial S ℝ))
      (Ideal.span ({p} : Set (MvPolynomial S ℝ))) := by
  refine mOrd.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_
  · intro g _ hg
    exact isUnit_iff_ne_zero.mpr (mOrd.leadingCoeff_ne_zero_iff.mpr hg)
  · intro g₁ hg₁ g₂ hg₂
    rw [Set.mem_singleton_iff.mp hg₁, Set.mem_singleton_iff.mp hg₂, MonomialOrder.sPolynomial_self]
    exact mOrd.isRemainder_zero_left_iff.mpr rfl

/-! ## Unary-Alphabet Sharpness (`Subsingleton Γ`): `lem:cc2` and `lem:halting` Hold -/

/-- Helper: in a `Subsingleton Γ`, every word of length `n` equals `(of a) ^ n`. -/
private lemma freeMonoid_eq_of_pow {Γ : Type*} [Subsingleton Γ] (a : Γ) (w : FreeMonoid Γ) :
    w = FreeMonoid.of a ^ w.toList.length := by
  apply FreeMonoid.toListEquiv.injective
  have hpow : ∀ n : ℕ, (FreeMonoid.of a ^ n).toList = List.replicate n a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
      rfl
  change w.toList = (FreeMonoid.of a ^ w.toList.length).toList
  rw [hpow]
  exact List.eq_replicate_iff.mpr ⟨rfl, fun b _ ↦ Subsingleton.elim b a⟩

/-- Helper: in a `Subsingleton Γ`, two words with the same length are equal. -/
private lemma freeMonoid_eq_of_length_eq {Γ : Type*} [Subsingleton Γ] {u v : FreeMonoid Γ}
    (h : u.toList.length = v.toList.length) : u = v := by
  apply FreeMonoid.toListEquiv.injective
  refine List.ext_getElem h fun i hi₁ hi₂ ↦ Subsingleton.elim _ _

/-- **Sharpness of `|Σ| ≥ 2` for Lemma `lem:cc2`**: over a unary (or empty) alphabet
`[Subsingleton Γ]`, every finite tree is a linear chain, so Lemma `lem:cc2` holds. -/
theorem lem_cc2_of_subsingleton {Γ S : Type*} [Fintype Γ] [Subsingleton Γ]
    (A : PKAAutomaton Γ S) (I : Ideal (MvPolynomial S ℝ))
    (hstep : ∀ (a : Γ) (n : ℕ) (p : MvPolynomial S ℝ), p ∈ I → A.dStep a n p ∈ I) :
    ∀ (T : FiniteTree Γ) (x : FreeMonoid Γ), x ∈ T.boundary →
      ∀ (m : FreeMonoid Γ →₀ ℕ), (∀ w ∈ m.support, w ∈ T.carrier) →
        ∀ p : MvPolynomial S ℝ, p ∈ I → A.dTreeAt T x m p ∈ I := by
  classical
  intro T
  suffices ∀ n (T : FiniteTree Γ), T.carrier.card = n →
      ∀ (x : FreeMonoid Γ), x ∈ T.boundary →
      ∀ (m : FreeMonoid Γ →₀ ℕ), (∀ w ∈ m.support, w ∈ T.carrier) →
        ∀ p : MvPolynomial S ℝ, p ∈ I → A.dTreeAt T x m p ∈ I from
    this T.carrier.card T rfl
  intro n
  induction n with
  | zero =>
    intro T hcard x hx m hm p hp
    have hT : T = FiniteTree.empty := by
      ext w
      simp [Finset.card_eq_zero.mp hcard]
    subst hT
    have hx1 : x = 1 := by simpa [FiniteTree.boundary_empty] using hx
    have hm0 : m = 0 := by
      ext w
      by_contra hne
      have hw := hm w (Finsupp.mem_support_iff.mpr hne)
      simp at hw
    subst hx1; subst hm0
    rwa [A.dTreeAt_empty p]
  | succ n ih =>
    intro T hcard x hx m hm p hp
    have hne : T.carrier.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huT, hmax⟩ := Finset.exists_max_image T.carrier (fun w ↦ w.toList.length) hne
    have h1T : (1 : FreeMonoid Γ) ∈ T.carrier := T.prefix_closed huT (one_isWordPrefix u)
    have hx_ne : x ≠ 1 := fun h1 ↦
      ((FiniteTree.isBoundary_iff T x).mp ((T.mem_boundary_iff x).mp hx)).1 (h1 ▸ h1T)
    have hlist_ne : x.toList ≠ [] := fun hnil ↦ hx_ne (FreeMonoid.toListEquiv.injective hnil)
    obtain ⟨a, _, _⟩ := List.exists_cons_of_ne_nil hlist_ne
    have hT_eq : T.carrier = (Finset.range (u.toList.length + 1)).image (FreeMonoid.of a ^ ·) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · intro hwT
        refine ⟨w.toList.length, Nat.lt_succ_of_le (hmax w hwT), (freeMonoid_eq_of_pow a w).symm⟩
      · rintro ⟨k, hk, rfl⟩
        have hpref : IsWordPrefix (FreeMonoid.of a ^ k) u := by
          rw [freeMonoid_eq_of_pow a u]
          refine isWordPrefix_iff_exists_mul.mpr ⟨FreeMonoid.of a ^ (u.toList.length - k), ?_⟩
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hk)]
        exact T.prefix_closed huT hpref
    have hx_eq : x = u * FreeMonoid.of a := by
      have hx_bdy := (FiniteTree.isBoundary_iff T x).mp ((T.mem_boundary_iff x).mp hx)
      have hx_gt : u.toList.length < x.toList.length := by
        by_contra hle
        push Not at hle
        apply hx_bdy.1
        rw [hT_eq, Finset.mem_image]
        exact ⟨x.toList.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
          (freeMonoid_eq_of_pow a x).symm⟩
      have hx_le : x.toList.length ≤ u.toList.length + 1 := by
        by_contra hgt
        push Not at hgt
        let y : FreeMonoid Γ := FreeMonoid.of a ^ (u.toList.length + 1)
        have hy_len : y.toList.length = u.toList.length + 1 := by
          have hpow : ∀ k : ℕ, (FreeMonoid.of a ^ k).toList.length = k := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk => rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ihk]; simp
          exact hpow _
        have hy_pref : IsWordPrefix y x := by
          rw [freeMonoid_eq_of_pow a x]
          refine isWordPrefix_iff_exists_mul.mpr
            ⟨FreeMonoid.of a ^ (x.toList.length - (u.toList.length + 1)), ?_⟩
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        have hy_ne : y ≠ x := fun h ↦ by
          have := congrArg (fun z : FreeMonoid Γ ↦ z.toList.length) h
          omega
        have hyT : y ∈ T.carrier := hx_bdy.2 y hy_pref hy_ne
        have := hmax y hyT
        omega
      apply freeMonoid_eq_of_length_eq
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton]
      omega
    let T' : FiniteTree Γ :=
      { carrier := T.carrier.erase u
        prefix_closed := fun {v w} hw hvw ↦ by
          rw [Finset.mem_erase] at hw ⊢
          refine ⟨fun hvu ↦ hw.1 ?_, T.prefix_closed hw.2 hvw⟩
          subst hvu
          obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp hvw
          have hlen_w := hmax w hw.2
          have hzlen : z.toList.length = 0 := by
            have := congrArg (fun y : FreeMonoid Γ ↦ y.toList.length) hz
            rw [FreeMonoid.toList_mul, List.length_append] at this
            omega
          have hz1 : z = 1 :=
            FreeMonoid.toListEquiv.injective (List.eq_nil_of_length_eq_zero hzlen)
          simpa [hz1] using hz }
    have hu_bdy : u ∈ T'.boundary := by
      rw [FiniteTree.mem_boundary_iff, FiniteTree.isBoundary_iff]
      exact ⟨Finset.notMem_erase u T.carrier, fun v hvu hvne ↦
        Finset.mem_erase.mpr ⟨hvne, T.prefix_closed huT hvu⟩⟩
    have hcard' : T'.carrier.card = n := by
      change (T.carrier.erase u).card = n
      rw [Finset.card_erase_of_mem huT]
      omega
    have hT_graft : T'.graft u FiniteTree.singletonOne hu_bdy = T := by
      rw [FiniteTree.graft_singletonOne]
      ext w
      simp only [FiniteTree.mem_insert_iff, T', Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huT]
      · simp [hwu]
    let m' : FreeMonoid Γ →₀ ℕ := m.erase u
    have hm'_supp : ∀ w ∈ m'.support, w ∈ T'.carrier := by
      intro w hw
      have hw' : w ≠ u ∧ w ∈ m.support := by
        simpa [m', Finsupp.support_erase] using hw
      exact Finset.mem_erase.mpr ⟨hw'.1, hm w hw'.2⟩
    have hm_split : monomShift u (Finsupp.single 1 (m u)) + m' = m := by
      ext w
      have hsingle : monomShift u (Finsupp.single (1 : FreeMonoid Γ) (m u)) =
          Finsupp.single u (m u) := by
        rw [monomShift_single, mul_one]
      rw [Finsupp.add_apply, hsingle]
      by_cases hwu : w = u
      · subst hwu; simp [m']
      · simp [m', hwu]
    have ha_bdy : FreeMonoid.of a ∈ (FiniteTree.singletonOne : FiniteTree Γ).boundary := by
      rw [FiniteTree.mem_boundary_singletonOne_iff]
      exact ⟨a, rfl⟩
    have h1_supp : ∀ w ∈ (Finsupp.single (1 : FreeMonoid Γ) (m u)).support,
        w ∈ (FiniteTree.singletonOne : FiniteTree Γ).carrier := by
      intro w hw
      have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      subst hw1
      simp
    have hcc := A.lem_cc T' FiniteTree.singletonOne hu_bdy ha_bdy hm'_supp h1_supp p
    rw [hT_graft, ← hx_eq, hm_split] at hcc
    rw [hcc]
    exact hstep a (m u) _ (ih T' hcard' u hu_bdy m' hm'_supp p hp)

/-- **Sharpness of `|Σ| ≥ 2` for Lemma `lem:halting`**: over a unary (or empty) alphabet
`[Subsingleton Γ]`, Lemma `lem:halting` holds. -/
theorem lem_halting_of_subsingleton {Γ S : Type*} [Fintype Γ] [Subsingleton Γ]
    (A : PKAAutomaton Γ S) (B : Set (MvPolynomial S ℝ)) (p : MvPolynomial S ℝ)
    (hp : p ∈ Ideal.span B)
    (hB : ∀ (a : Γ) (n : ℕ) (b : MvPolynomial S ℝ), b ∈ B → A.dStep a n b ∈ Ideal.span B) :
    A.forwardIdeal p ≤ Ideal.span B := by
  rw [PKAAutomaton.forwardIdeal, Ideal.span_le]
  rintro q ⟨T, x, hx, m, hm, rfl⟩
  have hpres : ∀ (a : Γ) (n : ℕ) (r : MvPolynomial S ℝ),
      r ∈ Ideal.span B → A.dStep a n r ∈ Ideal.span B :=
    fun a ↦ A.lem_preservebasis B a (hB a)
  exact lem_cc2_of_subsingleton A (Ideal.span B) hpres T x hx m hm p hp

/-! ## Refutation Automaton (`|Σ| = 2`, 4 States) and Public Disproof Theorems -/

/-- Counterexample automaton over binary alphabet `Fin 2` (`a = 0, b = 1`) and 4 states
`Fin 4` (`s₁ = 0, s₂ = 1, t₁ = 2, t₂ = 3`):
- `θ(s₁) = (1/2)(a · t₁)(b · t₁) + (1/2)(a · t₂)(b · t₂)`
- `θ(s₂) = (1/2)(a · t₁)(b · t₂) + (1/2)(a · t₂)(b · t₁)`
- `θ(t₁) = ε`
- `θ(t₂) = 1`
so `θ(s₁ - s₂) = (1/2)(a · (t₁ - t₂))(b · (t₁ - t₂))`. -/
noncomputable def refutationAutomaton : PKAAutomaton (Fin 2) (Fin 4) where
  step
    | 0 =>
      MvPolynomial.monomial
        (Finsupp.single (some (0, 2)) 1 + Finsupp.single (some (1, 2)) 1) (1 / 2 : ℝ) +
      MvPolynomial.monomial
        (Finsupp.single (some (0, 3)) 1 + Finsupp.single (some (1, 3)) 1) (1 / 2 : ℝ)
    | 1 =>
      MvPolynomial.monomial
        (Finsupp.single (some (0, 2)) 1 + Finsupp.single (some (1, 3)) 1) (1 / 2 : ℝ) +
      MvPolynomial.monomial
        (Finsupp.single (some (0, 3)) 1 + Finsupp.single (some (1, 2)) 1) (1 / 2 : ℝ)
    | 2 => MvPolynomial.X none
    | 3 => 1
  coeff_nonneg s m := by
    fin_cases s
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      split_ifs <;> norm_num
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      split_ifs <;> norm_num
    · rw [MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · rw [MvPolynomial.coeff_one]
      split_ifs <;> norm_num
  eval_one s := by
    fin_cases s
    · simp only [map_add, MvPolynomial.eval_monomial]
      have h1 : ∀ d : Option (Fin 2 × Fin 4) →₀ ℕ, (d.prod fun _ e ↦ (1 : ℝ) ^ e) = 1 :=
        fun d ↦ by simp [Finsupp.prod]
      rw [h1, h1]
      norm_num
    · simp only [map_add, MvPolynomial.eval_monomial]
      have h1 : ∀ d : Option (Fin 2 × Fin 4) →₀ ℕ, (d.prod fun _ e ↦ (1 : ℝ) ^ e) = 1 :=
        fun d ↦ by simp [Finsupp.prod]
      rw [h1, h1]
      norm_num
    · simp
    · simp

/-- Seed polynomial `p₀ = s₁ - s₂ ∈ ℝ[Fin 4]` for the counterexample refutations. -/
noncomputable def refutationSeed : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X 0 - MvPolynomial.X 1

/-- Non-vacuity witness for `refutationAutomaton` and `refutationSeed`: the automaton has 2 distinct
letters, 4 distinct states, `refutationSeed ≠ 0`, and `refutationSeed ∈ ker 𝟏`. -/
theorem refutationAutomaton_nonvacuous :
    (FreeMonoid.of (0 : Fin 2) ≠ FreeMonoid.of 1) ∧
    (refutationSeed ≠ 0) ∧
    (refutationSeed ∈ RingHom.ker (onePoly (Fin 4)).toRingHom) ∧
    (refutationAutomaton.struct 2 ≠ refutationAutomaton.struct 3) := by
  refine ⟨fun h ↦ by have h01 := FreeMonoid.of_injective h; simp at h01, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)) h0
    simp [refutationSeed] at hev
  · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp [refutationSeed]
  · intro h23
    rw [PKAAutomaton.struct_eq_embedStep, PKAAutomaton.struct_eq_embedStep] at h23
    have hev := congrArg (MvPolynomial.eval
      (fun g : FreeMonoid (Fin 2) ⊕ (FreeMonoid (Fin 2) × Fin 4) ↦
        match g with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 0)) h23
    simp [refutationAutomaton] at hev

/-- Helper: explicit `struct` value at state `2` of `refutationAutomaton`. -/
private lemma refutation_struct_2 :
    refutationAutomaton.struct 2 = MvPolynomial.X (Sum.inl (1 : FreeMonoid (Fin 2))) := by
  rw [PKAAutomaton.struct_eq_embedStep]
  change PKAAutomaton.embedStep (Fin 2) (Fin 4) (MvPolynomial.X none) = _
  exact PKAAutomaton.embedStep_X_none (Fin 2) (Fin 4)

/-- Helper: explicit `struct` value at state `3` of `refutationAutomaton`. -/
private lemma refutation_struct_3 :
    refutationAutomaton.struct 3 = (1 : FreeSRAlgebra (Fin 2) (Fin 4)) := by
  rw [PKAAutomaton.struct_eq_embedStep]
  change PKAAutomaton.embedStep (Fin 2) (Fin 4) 1 = 1
  exact map_one _

/-- Helper: `partialEvalFS {w} refutationAutomaton.structHom` on state `2` at word `w`. -/
private lemma refutation_partialEval_state2 (w : FreeMonoid (Fin 2)) :
    partialEvalFS {w} refutationAutomaton.structHom (MvPolynomial.X (Sum.inr (w, (2 : Fin 4)))) =
      MvPolynomial.X (Sum.inl w) := by
  have hw1 : (MvPolynomial.X (Sum.inr (w, (2 : Fin 4))) : FreeSRAlgebra (Fin 2) (Fin 4)) =
      MvPolynomial.X (Sum.inr (w * 1, 2)) := by rw [mul_one]
  rw [hw1, partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton w) _ rfl 1 2,
    PKAAutomaton.structHom_X_inr_one, refutation_struct_2, freeSR_act_X_inl, mul_one]

/-- Helper: `partialEvalFS {w} refutationAutomaton.structHom` on state `3` at word `w`. -/
private lemma refutation_partialEval_state3 (w : FreeMonoid (Fin 2)) :
    partialEvalFS {w} refutationAutomaton.structHom (MvPolynomial.X (Sum.inr (w, (3 : Fin 4)))) =
      1 := by
  have hw1 : (MvPolynomial.X (Sum.inr (w, (3 : Fin 4))) : FreeSRAlgebra (Fin 2) (Fin 4)) =
      MvPolynomial.X (Sum.inr (w * 1, 3)) := by rw [mul_one]
  rw [hw1, partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton w) _ rfl 1 3,
    PKAAutomaton.structHom_X_inr_one, refutation_struct_3, map_one]

/-- Helper: explicit polynomial formula for `θ(s₁ - s₂)` in `refutationAutomaton`. -/
private lemma refutation_struct_seed :
    refutationAutomaton.structHom (embedPoly (Fin 2) (Fin 4) refutationSeed) =
      embedInr (Fin 2) (Fin 4)
        ((1 / 2 : ℝ) •
          ((MvPolynomial.X (FreeMonoid.of (0 : Fin 2), (2 : Fin 4)) -
            MvPolynomial.X (FreeMonoid.of (0 : Fin 2), (3 : Fin 4))) *
           (MvPolynomial.X (FreeMonoid.of (1 : Fin 2), (2 : Fin 4)) -
            MvPolynomial.X (FreeMonoid.of (1 : Fin 2), (3 : Fin 4))))) := by
  have hmon : ∀ g₁ g₂ : Option (Fin 2 × Fin 4),
      MvPolynomial.monomial (Finsupp.single g₁ 1 + Finsupp.single g₂ 1) (1 / 2 : ℝ) =
        MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X g₁ * MvPolynomial.X g₂) := by
    intro g₁ g₂
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.C_mul_monomial, mul_one]
  simp only [refutationSeed, map_sub, embedPoly_X, PKAAutomaton.structHom_X_inr_one,
    PKAAutomaton.struct_eq_embedStep]
  change PKAAutomaton.embedStep (Fin 2) (Fin 4) (refutationAutomaton.step 0) -
      PKAAutomaton.embedStep (Fin 2) (Fin 4) (refutationAutomaton.step 1) = _
  simp only [refutationAutomaton, hmon, map_add, map_mul, map_sub,
    PKAAutomaton.embedStep_X_some, embedInr_X, embedInr_C, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  have hC : PKAAutomaton.embedStep (Fin 2) (Fin 4) (MvPolynomial.C (1 / 2 : ℝ)) =
      MvPolynomial.C (1 / 2 : ℝ) := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (PKAAutomaton.embedStep (Fin 2) (Fin 4)).commutes (1 / 2 : ℝ)
  rw [hC]
  ring

/-- Every single-step marginalization `d_{ε, c}^{ε^n}(s₁ - s₂)` vanishes identically. -/
theorem refutation_dStep_eq_zero (c : Fin 2) (n : ℕ) :
    refutationAutomaton.dStep c n refutationSeed = 0 := by
  classical
  have hd : refutationAutomaton.dTree FiniteTree.singletonOne (Finsupp.single 1 n) refutationSeed =
      if Finsupp.single (1 : FreeMonoid (Fin 2)) n = 0 then
        (1 / 2 : ℝ) •
          ((MvPolynomial.X (FreeMonoid.of (0 : Fin 2), (2 : Fin 4)) -
            MvPolynomial.X (FreeMonoid.of (0 : Fin 2), (3 : Fin 4))) *
           (MvPolynomial.X (FreeMonoid.of (1 : Fin 2), (2 : Fin 4)) -
            MvPolynomial.X (FreeMonoid.of (1 : Fin 2), (3 : Fin 4))))
      else 0 := by
    rw [refutationAutomaton.dTree_eq_coeff, refutationAutomaton.structTree_singletonOne,
      refutation_struct_seed, sumAlgEquiv_embedInr, MvPolynomial.coeff_C]
    by_cases h0 : Finsupp.single (1 : FreeMonoid (Fin 2)) n = 0
    · simp [h0]
    · simp [h0, Ne.symm h0]
  unfold PKAAutomaton.dStep
  rw [refutationAutomaton.dTreeAt_eq_aeval, hd]
  split_ifs with h0
  · fin_cases c
    · have hne : FreeMonoid.of (1 : Fin 2) ≠ FreeMonoid.of (0 : Fin 2) := fun h ↦ by
        have h10 := FreeMonoid.of_injective h; simp at h10
      simp [hne]
    · have hne : FreeMonoid.of (0 : Fin 2) ≠ FreeMonoid.of (1 : Fin 2) := fun h ↦ by
        have h01 := FreeMonoid.of_injective h; simp at h01
      simp [hne]
  · simp

/-- Explicit witness tree `T_a = {ε, a}` and marginalization
`d_{T_a, b}^{a · ε}(s₁ - s₂) = (1/2)(t₁ - t₂)`. -/
private lemma refutation_dTreeAt_Ta :
    ∃ T_a : FiniteTree (Fin 2),
      FreeMonoid.of 1 ∈ T_a.boundary ∧
      (∀ w ∈ (Finsupp.single (FreeMonoid.of (0 : Fin 2)) 1).support, w ∈ T_a.carrier) ∧
      refutationAutomaton.dTreeAt T_a (FreeMonoid.of 1)
          (Finsupp.single (FreeMonoid.of (0 : Fin 2)) 1) refutationSeed =
        (1 / 2 : ℝ) • (MvPolynomial.X 2 - MvPolynomial.X 3) := by
  classical
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let b : FreeMonoid (Fin 2) := FreeMonoid.of 1
  have hab : a ≠ b := fun h ↦ by have h01 := FreeMonoid.of_injective h; simp at h01
  have hnot_ab : ¬ IsWordPrefix a b := by
    intro hp
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp hp
    have hhd := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.head?) hz
    simp [a, b] at hhd
  have ha_bdy : a ∈ (FiniteTree.singletonOne : FiniteTree (Fin 2)).boundary :=
    (FiniteTree.mem_boundary_singletonOne_iff a).mpr ⟨0, rfl⟩
  let T_a : FiniteTree (Fin 2) := FiniteTree.singletonOne.insert a ha_bdy
  have hb_bdy : b ∈ T_a.boundary := by
    rw [FiniteTree.mem_boundary_insert_iff]
    exact Or.inl ⟨(FiniteTree.mem_boundary_singletonOne_iff b).mpr ⟨1, rfl⟩, hab.symm⟩
  refine ⟨T_a, hb_bdy, ?_, ?_⟩
  · intro w hw
    have hwa : w = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hwa
    exact (FiniteTree.mem_insert_iff FiniteTree.singletonOne ha_bdy a).mpr (Or.inl rfl)
  · have hstep : refutationAutomaton.structTree T_a (embedPoly (Fin 2) (Fin 4) refutationSeed) =
        embedInr (Fin 2) (Fin 4)
          ((1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4)))) *
          monomEps (Finsupp.single a 1) +
        embedInr (Fin 2) (Fin 4)
          (-((1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4))))) *
          monomEps 0 := by
      rw [refutationAutomaton.structTree_insert FiniteTree.singletonOne ha_bdy, AlgHom.coe_comp,
        Function.comp_apply, refutationAutomaton.structTree_singletonOne, refutation_struct_seed]
      have hpa2 := refutation_partialEval_state2 a
      have hpa3 := refutation_partialEval_state3 a
      have hpb : ∀ s : Fin 4, partialEvalFS {a} refutationAutomaton.structHom
          (MvPolynomial.X (Sum.inr (b, s))) = MvPolynomial.X (Sum.inr (b, s)) := by
        intro s
        refine partialEvalFS_X_inr_of_not_prefix _ (fun u hu ↦ ?_) s
        rw [Set.mem_singleton_iff.mp hu]
        exact hnot_ab
      dsimp only [a, b] at hpa2 hpa3 hpb ⊢
      have hC : partialEvalFS {FreeMonoid.of (0 : Fin 2)} refutationAutomaton.structHom
          (MvPolynomial.C (1 / 2 : ℝ)) = MvPolynomial.C (1 / 2 : ℝ) := by
        rw [← MvPolynomial.algebraMap_eq]
        exact (partialEvalFS _ _).commutes (1 / 2 : ℝ)
      simp only [map_mul, map_sub, map_neg, embedInr_X, embedInr_C,
        MvPolynomial.algebraMap_eq, Algebra.smul_def, hC, hpa2, hpa3, hpb,
        monomEps_zero, monomEps_single, pow_one, mul_one]
      ring
    have hd : refutationAutomaton.dTree T_a (Finsupp.single a 1) refutationSeed =
        (1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4))) := by
      rw [refutationAutomaton.dTree_eq_coeff, hstep, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply]
      have h1 : (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid (Fin 2)) (FreeMonoid (Fin 2) × Fin 4)
          (embedInr (Fin 2) (Fin 4)
            ((1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4)))) *
            monomEps (Finsupp.single a 1))).coeff (Finsupp.single a 1) =
          (1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4))) := by
        rw [map_mul, sumAlgEquiv_embedInr, monomEps_single, pow_one, MvPolynomial.sumAlgEquiv_X_inl,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        simp
      have h2 : (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid (Fin 2)) (FreeMonoid (Fin 2) × Fin 4)
          (embedInr (Fin 2) (Fin 4)
            (-((1 / 2 : ℝ) • (MvPolynomial.X (b, (2 : Fin 4)) - MvPolynomial.X (b, (3 : Fin 4))))) *
            monomEps 0)).coeff (Finsupp.single a 1) = 0 := by
        rw [monomEps_zero, mul_one, sumAlgEquiv_embedInr, MvPolynomial.coeff_C]
        have hne0 : (0 : FreeMonoid (Fin 2) →₀ ℕ) ≠ Finsupp.single a 1 := by
          intro h
          have hpt := DFunLike.congr_fun h a
          simp at hpt
        simp [hne0]
      rw [h1, h2, add_zero]
    rw [refutationAutomaton.dTreeAt_eq_aeval, hd]
    simp [b]

/-- Helper: `(1/2)(t₁ - t₂) ∉ Ideal.span {s₁ - s₂}`. -/
private lemma half_sub_notMem_span_seed :
    ((1 / 2 : ℝ) • (MvPolynomial.X (2 : Fin 4) - MvPolynomial.X 3)) ∉
      Ideal.span ({refutationSeed} : Set (MvPolynomial (Fin 4) ℝ)) := by
  intro hmem
  let v : Fin 4 → ℝ := fun
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 0
  have hker : Ideal.span ({refutationSeed} : Set (MvPolynomial (Fin 4) ℝ)) ≤
      RingHom.ker (MvPolynomial.eval v) := by
    rw [Ideal.span_le]
    rintro q hq
    rw [Set.mem_singleton_iff.mp hq, SetLike.mem_coe, RingHom.mem_ker]
    simp [refutationSeed, v]
  have h0 : MvPolynomial.eval v
      ((1 / 2 : ℝ) • (MvPolynomial.X (2 : Fin 4) - MvPolynomial.X 3)) = 0 :=
    RingHom.mem_ker.mp (hker hmem)
  simp [v] at h0

/-- **Refutation of Lemma `lem:cc2` (`main.tex:875-878`)**:
there exist a finite alphabet `Fin 2`, finite state space `Fin 4`, probabilistic Kleene automaton
`A`, and ideal `I = Ideal.span {s₁ - s₂}` such that every single-step operator `d_{ε, c}^{ε^n}`
preserves membership in `I`, yet `d_{T, b}^{a · ε}(s₁ - s₂) ∉ I` for `T = {ε, a}`. -/
theorem lem_cc2_refuted :
    ¬ (∀ {Γ S : Type} [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
        (I : Ideal (MvPolynomial S ℝ)),
        (∀ (a : Γ) (n : ℕ) (p : MvPolynomial S ℝ), p ∈ I → A.dStep a n p ∈ I) →
        ∀ (T : FiniteTree Γ) (x : FreeMonoid Γ), x ∈ T.boundary →
          ∀ (m : FreeMonoid Γ →₀ ℕ), (∀ w ∈ m.support, w ∈ T.carrier) →
            ∀ (p : MvPolynomial S ℝ), p ∈ I → A.dTreeAt T x m p ∈ I) := by
  intro hclaim
  let I : Ideal (MvPolynomial (Fin 4) ℝ) := Ideal.span {refutationSeed}
  have hpres : ∀ (c : Fin 2) (n : ℕ) (p : MvPolynomial (Fin 4) ℝ),
      p ∈ I → refutationAutomaton.dStep c n p ∈ I := by
    intro c
    refine refutationAutomaton.lem_preservebasis {refutationSeed} c fun n b hb ↦ ?_
    rw [Set.mem_singleton_iff.mp hb, refutation_dStep_eq_zero c n]
    exact Ideal.zero_mem _
  obtain ⟨T_a, hb, hm_supp, hval⟩ := refutation_dTreeAt_Ta
  have hmem := hclaim refutationAutomaton I hpres T_a (FreeMonoid.of 1) hb
    (Finsupp.single (FreeMonoid.of 0) 1) hm_supp refutationSeed
    (Ideal.subset_span (Set.mem_singleton _))
  rw [hval] at hmem
  exact half_sub_notMem_span_seed hmem

/-- **Refutation of Lemma `lem:halting` (`main.tex:905-908`)**:
with `B₀ = {s₁ - s₂}`, `p₀ ∈ ⟨B₀⟩` and `d_{ε, c}^{ε^n}(b) ∈ ⟨B₀⟩` for all `c, n, b ∈ B₀`,
yet `J_{p₀} ⊈ ⟨B₀⟩`. -/
theorem lem_halting_refuted :
    ¬ (∀ {Γ S : Type} [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
        (B : Set (MvPolynomial S ℝ)) (p : MvPolynomial S ℝ),
        p ∈ Ideal.span B →
        (∀ (a : Γ) (n : ℕ) (b : MvPolynomial S ℝ), b ∈ B → A.dStep a n b ∈ Ideal.span B) →
        A.forwardIdeal p ≤ Ideal.span B) := by
  intro hclaim
  have hB : ∀ (c : Fin 2) (n : ℕ) (b : MvPolynomial (Fin 4) ℝ),
      b ∈ ({refutationSeed} : Set (MvPolynomial (Fin 4) ℝ)) →
        refutationAutomaton.dStep c n b ∈ Ideal.span {refutationSeed} := by
    intro c n b hb
    rw [Set.mem_singleton_iff.mp hb, refutation_dStep_eq_zero c n]
    exact Ideal.zero_mem _
  have hle := hclaim refutationAutomaton {refutationSeed} refutationSeed
    (Ideal.subset_span (Set.mem_singleton _)) hB
  obtain ⟨T_a, hb, hm_supp, hval⟩ := refutation_dTreeAt_Ta
  have hinJ : refutationAutomaton.dTreeAt T_a (FreeMonoid.of 1)
      (Finsupp.single (FreeMonoid.of 0) 1) refutationSeed ∈
      refutationAutomaton.forwardIdeal refutationSeed :=
    Ideal.subset_span ⟨T_a, FreeMonoid.of 1, hb, Finsupp.single (FreeMonoid.of 0) 1, hm_supp, rfl⟩
  have hinI := hle hinJ
  rw [hval] at hinI
  exact half_sub_notMem_span_seed hinI

/-- In `refutationAutomaton`, states `s₁ = 0` and `s₂ = 1` are NOT behaviorally equivalent:
`⟦δ_{s₁}⟧ ≠ ⟦δ_{s₂}⟧` (distinguished on the cylinder `[{a, b}]_{{ε, a, b}}` by `1 / 2 ≠ 0`). -/
theorem refutation_semMeasure_ne :
    refutationAutomaton.semMeasure (FiniteSupportSignedMeasure.dirac (Pi.single 0 1)) ≠
      refutationAutomaton.semMeasure (FiniteSupportSignedMeasure.dirac (Pi.single 1 1)) := by
  classical
  intro heq
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let b : FreeMonoid (Fin 2) := FreeMonoid.of 1
  have hab : a ≠ b := fun h ↦ by cases FreeMonoid.of_injective h
  have hnot_ab : ¬ IsWordPrefix a b := by
    intro hp
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp hp
    have hhd := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.head?) hz
    simp [a, b] at hhd
  have ha_bdy : a ∈ (FiniteTree.singletonOne : FiniteTree (Fin 2)).boundary :=
    (FiniteTree.mem_boundary_singletonOne_iff a).mpr ⟨0, rfl⟩
  let T_a : FiniteTree (Fin 2) := FiniteTree.singletonOne.insert a ha_bdy
  have hb_bdy : b ∈ T_a.boundary := by
    rw [FiniteTree.mem_boundary_insert_iff]
    exact Or.inl ⟨(FiniteTree.mem_boundary_singletonOne_iff b).mpr ⟨1, rfl⟩, hab.symm⟩
  let T_ab : FiniteTree (Fin 2) := T_a.insert b hb_bdy
  let β : FreeMonoid (Fin 2) → ℕ := fun w ↦ if w = a ∨ w = b then 1 else 0
  have hphi : (FiniteSupportSignedMeasure.phiEquiv (Fin 4)).symm
      (FiniteSupportSignedMeasure.dirac (Pi.single 0 1) -
       FiniteSupportSignedMeasure.dirac (Pi.single 1 1)) = refutationSeed := by
    apply (FiniteSupportSignedMeasure.phiEquiv (Fin 4)).injective
    simp [refutationSeed]
  have hdiff0 : (refutationAutomaton.semHom
      (embedPoly (Fin 2) (Fin 4) refutationSeed)).toSignedMeasure (cylinderSet T_ab β) = 0 := by
    rw [← hphi, ← refutationAutomaton.semMeasure_eq, refutationAutomaton.semMeasure_sub,
      heq, sub_self, SignedMultisetMeasure.toSignedMeasure_zero]
    rfl
  -- Compute `structTree T_ab (embedPoly refutationSeed)` explicitly
  have hstruct_Tab :
      refutationAutomaton.structTree T_ab (embedPoly (Fin 2) (Fin 4) refutationSeed) =
        (1 / 2 : ℝ) • ((MvPolynomial.X (Sum.inl a) - 1) * (MvPolynomial.X (Sum.inl b) - 1)) := by
    rw [refutationAutomaton.structTree_insert T_a hb_bdy,
      refutationAutomaton.structTree_insert FiniteTree.singletonOne ha_bdy,
      AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_comp, Function.comp_apply,
      refutationAutomaton.structTree_singletonOne, refutation_struct_seed]
    have hpa2 := refutation_partialEval_state2 a
    have hpa3 := refutation_partialEval_state3 a
    have hpb_skip : ∀ s : Fin 4, partialEvalFS {a} refutationAutomaton.structHom
        (MvPolynomial.X (Sum.inr (b, s))) = MvPolynomial.X (Sum.inr (b, s)) := by
      intro s
      refine partialEvalFS_X_inr_of_not_prefix _ (fun u hu ↦ ?_) s
      rw [Set.mem_singleton_iff.mp hu]
      exact hnot_ab
    have hpb2 := refutation_partialEval_state2 b
    have hpb3 := refutation_partialEval_state3 b
    dsimp only [a, b] at hpa2 hpa3 hpb_skip hpb2 hpb3 ⊢
    simp only [map_smul, map_mul, map_sub, map_one, embedInr_X,
      hpa2, hpa3, hpb_skip, hpb2, hpb3, partialEvalFS_X_inl, PKAAutomaton.structHom_X_inl]
  -- Compute `multisetMonom T_ab β = Finsupp.single a 1 + Finsupp.single b 1`
  have hm_ab : PKAAutomaton.multisetMonom T_ab β = Finsupp.single a 1 + Finsupp.single b 1 := by
    ext w
    have ha_in : a ∈ T_ab.carrier :=
      (FiniteTree.mem_insert_iff T_a hb_bdy a).mpr
        (Or.inr ((FiniteTree.mem_insert_iff FiniteTree.singletonOne ha_bdy a).mpr (Or.inl rfl)))
    have hb_in : b ∈ T_ab.carrier :=
      (FiniteTree.mem_insert_iff T_a hb_bdy b).mpr (Or.inl rfl)
    by_cases hwa : w = a
    · subst hwa; simp [PKAAutomaton.multisetMonom_apply_of_mem T_ab β ha_in, β, hab]
    · by_cases hwb : w = b
      · subst hwb; simp [PKAAutomaton.multisetMonom_apply_of_mem T_ab β hb_in, β, hab.symm]
      · have h0 : PKAAutomaton.multisetMonom T_ab β w = 0 := by
          by_cases hwT : w ∈ T_ab.carrier
          · simp [PKAAutomaton.multisetMonom_apply_of_mem T_ab β hwT, β, hwa, hwb]
          · by_contra hne
            exact hwT (PKAAutomaton.multisetMonom_support_subset T_ab β w
              (Finsupp.mem_support_iff.mpr hne))
        simp [h0, Ne.symm hwa, Ne.symm hwb]
  -- Extract coefficient of `Finsupp.single a 1 + Finsupp.single b 1` in `structTree T_ab`
  have hd_ab : refutationAutomaton.dTree T_ab (PKAAutomaton.multisetMonom T_ab β) refutationSeed =
      MvPolynomial.C (1 / 2 : ℝ) := by
    rw [refutationAutomaton.dTree_eq_coeff, hm_ab, hstruct_Tab]
    have hsum : MvPolynomial.sumAlgEquiv ℝ (FreeMonoid (Fin 2)) (FreeMonoid (Fin 2) × Fin 4)
        ((1 / 2 : ℝ) • ((MvPolynomial.X (Sum.inl a) - 1) * (MvPolynomial.X (Sum.inl b) - 1))) =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1)
          (MvPolynomial.C (1 / 2 : ℝ)) -
        MvPolynomial.monomial (Finsupp.single a 1) (MvPolynomial.C (1 / 2 : ℝ)) -
        MvPolynomial.monomial (Finsupp.single b 1) (MvPolynomial.C (1 / 2 : ℝ)) +
        MvPolynomial.C (MvPolynomial.C (1 / 2 : ℝ)) := by
      have hexpand : ((1 / 2 : ℝ) •
          ((MvPolynomial.X (Sum.inl a) - 1) * (MvPolynomial.X (Sum.inl b) - 1)) :
            FreeSRAlgebra (Fin 2) (Fin 4)) =
          MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl b)) -
          MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (Sum.inl a) -
          MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (Sum.inl b) +
          MvPolynomial.C (1 / 2 : ℝ) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [hexpand, map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
        MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.sumAlgEquiv_X_inl,
        MvPolynomial.sumAlgEquiv_X_inl]
      have hXab : (MvPolynomial.X a * MvPolynomial.X b :
          MvPolynomial (FreeMonoid (Fin 2)) (MvPolynomial (FreeMonoid (Fin 2) × Fin 4) ℝ)) =
          MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hX1 : ∀ w : FreeMonoid (Fin 2),
          MvPolynomial.C (MvPolynomial.C (1 / 2 : ℝ)) *
            (MvPolynomial.X w :
              MvPolynomial (FreeMonoid (Fin 2)) (MvPolynomial (FreeMonoid (Fin 2) × Fin 4) ℝ)) =
            MvPolynomial.monomial (Finsupp.single w 1) (MvPolynomial.C (1 / 2 : ℝ)) := fun w ↦ by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
      rw [hXab, MvPolynomial.C_mul_monomial, mul_one, hX1 a, hX1 b]
    rw [hsum]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
    have hne1 : Finsupp.single a 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h; have := DFunLike.congr_fun h b; simp [hab.symm] at this
    have hne2 : Finsupp.single b 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h; have := DFunLike.congr_fun h a; simp [hab] at this
    have hne0 : (0 : FreeMonoid (Fin 2) →₀ ℕ) ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h; have := DFunLike.congr_fun h a; simp [hab] at this
    simp [hne1, hne2, hne0]
  have hAdet := refutationAutomaton.lem_Adetermined_poly T_ab β refutationSeed
  rw [hd_ab, hdiff0] at hAdet
  have hhalf : oneHom (Fin 2) (Fin 4) (embedInr (Fin 2) (Fin 4) (MvPolynomial.C (1 / 2 : ℝ))) =
      (1 / 2 : ℝ) := by
    rw [embedInr_C, ← MvPolynomial.algebraMap_eq]
    exact (oneHom (Fin 2) (Fin 4)).toAlgHom.commutes (1 / 2 : ℝ)
  rw [hhalf] at hAdet
  norm_num at hAdet

/-- **Refutation of Section 6 Algorithm Soundness (`main.tex:914-938`)**:
for EVERY monomial order `mOrd` on `Fin 4`, the stage-0 basis `B₀ = {s₁ - s₂}` for
`μ = δ_{s₁}, ν = δ_{s₂}` in `refutationAutomaton` satisfies all four `AlgorithmInvariants` (1)–(4)
AND the `AlgorithmHaltingCond` (so the algorithm halts at stage 0 declaring `⟦μ⟧ = ⟦ν⟧`),
yet `⟦μ⟧ ≠ ⟦ν⟧`. -/
theorem algorithm_soundness_refuted (mOrd : MonomialOrder (Fin 4)) :
    ∃ (μ ν : FiniteSupportSignedMeasure (Fin 4)) (B : Set (MvPolynomial (Fin 4) ℝ)),
      refutationAutomaton.AlgorithmInvariants mOrd
        ((FiniteSupportSignedMeasure.phiEquiv (Fin 4)).symm (μ - ν)) B ∧
      refutationAutomaton.AlgorithmHaltingCond B ∧
      refutationAutomaton.semMeasure μ ≠ refutationAutomaton.semMeasure ν := by
  let μ : FiniteSupportSignedMeasure (Fin 4) := FiniteSupportSignedMeasure.dirac (Pi.single 0 1)
  let ν : FiniteSupportSignedMeasure (Fin 4) := FiniteSupportSignedMeasure.dirac (Pi.single 1 1)
  have hphi : (FiniteSupportSignedMeasure.phiEquiv (Fin 4)).symm (μ - ν) = refutationSeed := by
    apply (FiniteSupportSignedMeasure.phiEquiv (Fin 4)).injective
    simp [μ, ν, refutationSeed]
  refine ⟨μ, ν, {refutationSeed}, ?_, ?_, refutation_semMeasure_ne⟩
  · rw [hphi]
    refine ⟨Ideal.subset_span (Set.mem_singleton _),
      singleton_isGroebnerBasis mOrd refutationSeed, ?_, ?_⟩
    · rintro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact refutationAutomaton.self_mem_forwardIdeal refutationSeed
    · rintro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact refutationAutomaton_nonvacuous.2.2.1
  · intro c n b hb
    rw [Set.mem_singleton_iff.mp hb, refutation_dStep_eq_zero c n]
    exact Ideal.zero_mem _

end Papers.arxiv_2507_10980
