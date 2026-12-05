module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Joaquim Fernandes, "Equivalence of
   Halting Problem to Convergence of Power Series", arXiv:2509.16270 (v1),
   https://arxiv.org/abs/2509.16270. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16270.PowerSeriesToHalting
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.Jump.Iterate
public import TauCeti.Computability.TuringDegree
public import PaperLib.Computability.TuringDegree.DeltaTwo
public import PaperLib.Logic.ReverseMathematics.TuringIdeal
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Computability.Reduce
import Mathlib.Computability.TuringDegree
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Computability.RE

/-!
# Section 5 (Part 1): Canonical Code Sets, Halting Degree, and $\emptyset''$-Reduction

This module defines the canonical decision sets of `Nat.Partrec.Code` indices for computable
power series convergence in Section 5 of Antonio Joaquim Fernandes, *Equivalence of Halting
Problem to Convergence of Power Series* (`arXiv:2509.16270v1`, `main.tex`, lines 363–385),
establishes the 1-equivalence, many-one equivalence, and Turing equivalence of the natural-number
Halting Problem (`haltingProblemNat`) with $\emptyset'$ (`(∅ : Set ℕ).jump`), and constructs a
uniform computable reduction from $\emptyset''$ (`Set.jump^[2] ∅`) to arbitrary computable power
series convergence.

## Main Results

- **Canonical decision sets for arbitrary computable power series**:
  `ConvergentRealSeriesAtOneCodes`, `ConvergentComplexSeriesAtOneCodes`,
  `ConvergentComplexSeriesNonzeroCodes`, `ConvergentComplexSeriesEverywhereCodes`, and their
  `ℕ`-encoded sets (`haltingProblemNat`, `encodedCodeSet`).
- **Degree of the Halting Problem**:
  `oneOneEquiv_haltingProblemNat_haltingProblem`, `manyOneEquiv_haltingProblemNat_jump`, and
  `turingEquivalent_haltingProblemNat_jump`.
- **$\emptyset''$ reduction to arbitrary computable power series convergence**:
  `exists_sigma2_series_reduction`: constructs uniform computable code maps
  `codeR codeC : ℕ → Nat.Partrec.Code` reducing `Set.jump^[2] ∅` ($\emptyset''$,
  $\Sigma^0_2$-complete) simultaneously to real convergence at $z = 1$ and complex convergence at
  $z = 1$, at some $z \neq 0$, and everywhere on $\mathbb{C}$.
-/

public section

namespace Papers.arxiv_2509_16270

open Filter Topology Set Computability TauCeti.ArithmeticalHierarchy
  PaperLib.Computability PaperLib.ArithmeticalHierarchy

/-! ### Canonical Code Sets for Arbitrary Computable Power Series -/

/-- Canonical set of `Nat.Partrec.Code` codes representing computable real power series whose
value at $z = 1$ converges. -/
def ConvergentRealSeriesAtOneCodes : Set Nat.Partrec.Code :=
  {c | ∃ a : ℕ → ℝ, IsRealSeriesCode c a ∧ RealSeriesConvergesAtOne a}

/-- Canonical set of `Nat.Partrec.Code` codes representing computable complex power series that
converge at $z = 1$. -/
def ConvergentComplexSeriesAtOneCodes : Set Nat.Partrec.Code :=
  {c | ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ PowerSeriesConvergesAt a 1}

/-- Canonical set of `Nat.Partrec.Code` codes representing computable complex power series that
converge at some nonzero point $z \neq 0$. -/
def ConvergentComplexSeriesNonzeroCodes : Set Nat.Partrec.Code :=
  {c | ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt a z}

/-- Canonical set of `Nat.Partrec.Code` codes representing computable complex power series that
converge for every $z \in \mathbb{C}$. -/
def ConvergentComplexSeriesEverywhereCodes : Set Nat.Partrec.Code :=
  {c | ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ ∀ z : ℂ, PowerSeriesConvergesAt a z}

/-- Membership characterization for `ConvergentRealSeriesAtOneCodes`. -/
@[simp]
theorem mem_convergentRealSeriesAtOneCodes_iff {c : Nat.Partrec.Code} :
    c ∈ ConvergentRealSeriesAtOneCodes ↔
      ∃ a : ℕ → ℝ, IsRealSeriesCode c a ∧ RealSeriesConvergesAtOne a := by
  rfl

/-- Membership characterization for `ConvergentComplexSeriesAtOneCodes`. -/
@[simp]
theorem mem_convergentComplexSeriesAtOneCodes_iff {c : Nat.Partrec.Code} :
    c ∈ ConvergentComplexSeriesAtOneCodes ↔
      ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ PowerSeriesConvergesAt a 1 := by
  rfl

/-- Membership characterization for `ConvergentComplexSeriesNonzeroCodes`. -/
@[simp]
theorem mem_convergentComplexSeriesNonzeroCodes_iff {c : Nat.Partrec.Code} :
    c ∈ ConvergentComplexSeriesNonzeroCodes ↔
      ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt a z := by
  rfl

/-- Membership characterization for `ConvergentComplexSeriesEverywhereCodes`. -/
@[simp]
theorem mem_convergentComplexSeriesEverywhereCodes_iff {c : Nat.Partrec.Code} :
    c ∈ ConvergentComplexSeriesEverywhereCodes ↔
      ∃ a : ℕ → ℂ, IsComplexSeriesCode c a ∧ ∀ z : ℂ, PowerSeriesConvergesAt a z := by
  rfl

/-- Natural-number encoding of a set of `Nat.Partrec.Code` indices via `Denumerable.ofNat`. -/
def encodedCodeSet (S : Set Nat.Partrec.Code) : Set ℕ :=
  {n | Denumerable.ofNat Nat.Partrec.Code n ∈ S}

/-- Membership characterization for `encodedCodeSet`. -/
@[simp]
theorem mem_encodedCodeSet_iff {S : Set Nat.Partrec.Code} {n : ℕ} :
    n ∈ encodedCodeSet S ↔ Denumerable.ofNat Nat.Partrec.Code n ∈ S := by
  rfl

/-- Encoding a code `c` lies in `encodedCodeSet S` iff `c ∈ S`. -/
theorem encode_mem_encodedCodeSet_iff {S : Set Nat.Partrec.Code} {c : Nat.Partrec.Code} :
    Encodable.encode c ∈ encodedCodeSet S ↔ c ∈ S := by
  rw [mem_encodedCodeSet_iff, Denumerable.ofNat_encode]

/-- Natural-number encoding of `HaltingProblem` via `Denumerable.ofNat (Nat.Partrec.Code × ℕ)`. -/
def haltingProblemNat : Set ℕ :=
  {n | Denumerable.ofNat (Nat.Partrec.Code × ℕ) n ∈ HaltingProblem}

/-- Membership characterization for `haltingProblemNat`. -/
@[simp]
theorem mem_haltingProblemNat_iff {n : ℕ} :
    n ∈ haltingProblemNat ↔ Denumerable.ofNat (Nat.Partrec.Code × ℕ) n ∈ HaltingProblem := by
  rfl

/-- Encoding a pair `px` lies in `haltingProblemNat` iff `px ∈ HaltingProblem`. -/
theorem encode_mem_haltingProblemNat_iff {px : Nat.Partrec.Code × ℕ} :
    Encodable.encode px ∈ haltingProblemNat ↔ px ∈ HaltingProblem := by
  rw [mem_haltingProblemNat_iff, Denumerable.ofNat_encode]

/-- `haltingProblemNat` is 1-equivalent (`OneOneEquiv`) to `HaltingProblem`. -/
theorem oneOneEquiv_haltingProblemNat_haltingProblem :
    OneOneEquiv (· ∈ haltingProblemNat) (· ∈ HaltingProblem) :=
  ⟨⟨Denumerable.ofNat (Nat.Partrec.Code × ℕ), Computable.ofNat (Nat.Partrec.Code × ℕ),
      fun _ _ h ↦ by simpa using congrArg Encodable.encode h, fun _ ↦ Iff.rfl⟩,
    ⟨Encodable.encode, Primrec.encode.to_comp, Encodable.encode_injective,
      fun _ ↦ encode_mem_haltingProblemNat_iff.symm⟩⟩

/-- `haltingProblemNat` is many-one equivalent to the Turing jump `(∅ : Set ℕ).jump`. -/
theorem manyOneEquiv_haltingProblemNat_jump :
    ManyOneEquiv (· ∈ haltingProblemNat) (· ∈ (∅ : Set ℕ).jump) := by
  have hre_halt : REPred (· ∈ haltingProblemNat) := by
    obtain ⟨f, hf, _, hspec⟩ := oneOneEquiv_haltingProblemNat_haltingProblem.1
    exact REPred.of_manyOneReducible ⟨f, hf, hspec⟩ isOneOneComplete_haltingProblem.rePred
  have hre_jump : REPred (· ∈ (∅ : Set ℕ).jump) := by
    have hsig : IsSigma (∅ : Set ℕ) 1 (· ∈ (∅ : Set ℕ).jump) := by
      simpa using isSigma_succ_mem_iterate_jump (∅ : Set ℕ) 0
    obtain ⟨b, hb_in, hspec⟩ := isSigma_one_iff.mp hsig
    have hb : Computable b := computableIn_empty_oracle_iff.mp hb_in
    have hpred : ComputablePred (fun p : ℕ × ℕ ↦ b p = true) :=
      ⟨inferInstance, hb.of_eq fun p ↦ by simp⟩
    have hre_ex : REPred (fun x : ℕ ↦ ∃ y : ℕ, b (x, y) = true) :=
      ComputablePred.rePred_exists hpred
    have heq : (fun x : ℕ ↦ x ∈ (∅ : Set ℕ).jump) = fun x : ℕ ↦ ∃ y : ℕ, b (x, y) = true := by
      ext x
      exact hspec x
    rw [heq]
    exact hre_ex
  obtain ⟨f, hf, _, hf_spec⟩ := Set.oneOneReducible_jump_of_rePred (Z := ∅) hre_halt
  obtain ⟨g, hg, hg_spec⟩ := isOneOneComplete_haltingProblem.isManyOneComplete.manyOneReducible
    hre_jump
  exact ⟨⟨f, hf, hf_spec⟩,
    ⟨fun x ↦ Encodable.encode (g x), Primrec.encode.to_comp.comp hg,
      fun x ↦ (hg_spec x).trans encode_mem_haltingProblemNat_iff.symm⟩⟩

/-- `haltingProblemNat.oracle` is Turing equivalent to `(∅ : Set ℕ).jump.oracle` ($\emptyset'$). -/
theorem turingEquivalent_haltingProblemNat_jump :
    TuringEquivalent haltingProblemNat.oracle (∅ : Set ℕ).jump.oracle :=
  ⟨manyOneEquiv_haltingProblemNat_jump.1.turingReducible_oracle,
    manyOneEquiv_haltingProblemNat_jump.2.turingReducible_oracle⟩

/-! ### $\emptyset''$-Reduction to Computable Power Series Convergence -/

private theorem computable_ite {α : Type*} [Primcodable α] {p : α → Bool} {f g : α → ℕ}
    (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ if p a then f a else g a) := by
  have hcond : Primrec (fun q : Bool × ℕ × ℕ ↦ cond q.1 q.2.1 q.2.2) :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (hcond.to_comp.comp (hp.pair (hf.pair hg))).of_eq fun a ↦ by cases p a <;> rfl

private theorem computable_nat_rec {α : Type*} [Denumerable α] {g : α → ℕ}
    {h : α → ℕ × ℕ → ℕ} (hg : Computable g) (hh : Computable₂ h) :
    Computable₂ (fun a n ↦ Nat.rec (motive := fun _ ↦ ℕ) (g a) (fun k IH ↦ h a (k, IH)) n) := by
  have hleft : Computable (fun n : ℕ ↦ n.unpair.1) := (Primrec.nat_iff.mpr Nat.Primrec.left).to_comp
  have hright : Computable (fun n : ℕ ↦ n.unpair.2) :=
    (Primrec.nat_iff.mpr Nat.Primrec.right).to_comp
  have hg' : Nat.Partrec (fun n ↦ Part.some (g (Denumerable.ofNat α n))) :=
    Partrec.nat_iff.mp (hg.comp (Computable.ofNat α)).partrec
  have hh' : Nat.Partrec (fun p ↦ Part.some
      (h (Denumerable.ofNat α p.unpair.1) (p.unpair.2.unpair.1, p.unpair.2.unpair.2))) :=
    Partrec.nat_iff.mp (hh.comp ((Computable.ofNat α).comp hleft)
      ((hleft.comp hright).pair (hright.comp hright))).partrec
  have hprec : Computable (fun p : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ)
      (g (Denumerable.ofNat α p.unpair.1))
      (fun k IH ↦ h (Denumerable.ofNat α p.unpair.1) (k, IH)) p.unpair.2) := by
    refine Partrec.nat_iff.mpr ((Nat.Partrec.prec hg' hh').of_eq fun p ↦ ?_)
    simp only [Nat.unpaired, Nat.unpair_pair, PFun.coe_val]
    induction p.unpair.2 with
    | zero => rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [ih]
      simp
  exact (hprec.comp (Primrec.encode (α := α × ℕ)).to_comp).to₂.of_eq fun p ↦ by
    have hunp : (Encodable.encode p).unpair = (Encodable.encode p.1, p.2) :=
      Nat.unpair_pair (Encodable.encode p.1) p.2
    dsimp only
    rw [hunp]
    simp [Denumerable.ofNat_encode]

/-- Bounded universal check over `ℕ`: `allUpTo b x y n = 1` iff every `z ≤ n` satisfies
`b ((x, y), z) = true`. -/
private def allUpTo (b : (ℕ × ℕ) × ℕ → Bool) (x y : ℕ) : ℕ → ℕ
  | 0 => if b ((x, y), 0) then 1 else 0
  | k + 1 => allUpTo b x y k * (if b ((x, y), k + 1) then 1 else 0)

private theorem allUpTo_eq_zero_or_one (b : (ℕ × ℕ) × ℕ → Bool) (x y n : ℕ) :
    allUpTo b x y n = 0 ∨ allUpTo b x y n = 1 := by
  induction n with
  | zero => simp only [allUpTo]; cases b ((x, y), 0) <;> simp
  | succ k ih =>
    simp only [allUpTo]
    rcases ih with h | h
    · left; simp [h]
    · simp only [h, one_mul]; cases b ((x, y), k + 1) <;> simp

private theorem allUpTo_eq_one_iff (b : (ℕ × ℕ) × ℕ → Bool) (x y n : ℕ) :
    allUpTo b x y n = 1 ↔ ∀ z ≤ n, b ((x, y), z) = true := by
  induction n with
  | zero =>
    simp only [allUpTo, Nat.le_zero]
    cases h0 : b ((x, y), 0) <;> simp [h0]
  | succ k ih =>
    simp only [allUpTo, mul_eq_one, ih]
    have hlast : (if b ((x, y), k + 1) then (1 : ℕ) else 0) = 1 ↔ b ((x, y), k + 1) = true := by
      cases b ((x, y), k + 1) <;> simp
    rw [hlast]
    constructor
    · rintro ⟨hk, hsucc⟩ z hz
      rcases Nat.eq_or_lt_of_le hz with rfl | hlt
      · exact hsucc
      · exact hk z (Nat.lt_succ_iff.mp hlt)
    · intro h
      exact ⟨fun z hz ↦ h z (Nat.le_succ_of_le hz), h (k + 1) le_rfl⟩

private theorem allUpTo_ne_zero_iff (b : (ℕ × ℕ) × ℕ → Bool) (x y n : ℕ) :
    allUpTo b x y n ≠ 0 ↔ ∀ z ≤ n, b ((x, y), z) = true := by
  rw [← allUpTo_eq_one_iff]
  rcases allUpTo_eq_zero_or_one b x y n with h | h <;> simp [h]

private theorem computable_allUpTo {b : (ℕ × ℕ) × ℕ → Bool} (hb : Computable b) :
    Computable₂ (fun xy : ℕ × ℕ ↦ allUpTo b xy.1 xy.2) := by
  have h0 : Computable (fun xy : ℕ × ℕ ↦ if b (xy, 0) then (1 : ℕ) else 0) :=
    computable_ite (hb.comp (Computable.id.pair (Computable.const 0)))
      (Computable.const 1) (Computable.const 0)
  have hs : Computable₂ (fun (xy : ℕ × ℕ) (kih : ℕ × ℕ) ↦
      kih.2 * (if b (xy, kih.1 + 1) then (1 : ℕ) else 0)) := by
    have hb' : Computable (fun p : (ℕ × ℕ) × ℕ × ℕ ↦ b (p.1, p.2.1 + 1)) :=
      hb.comp (Computable.fst.pair (Computable.succ.comp (Computable.fst.comp Computable.snd)))
    have hbit := computable_ite hb' (Computable.const 1) (Computable.const 0)
    exact (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) hbit).to₂
  exact (computable_nat_rec h0 hs).of_eq fun p ↦ by
    induction p.2 with
    | zero => rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [ih]
      simp [allUpTo]

/-- Bounded search `minCand b x n m`: least `y < m` with `allUpTo b x y n ≠ 0`, or `n + 1` if none
exists. -/
private def minCand (b : (ℕ × ℕ) × ℕ → Bool) (x n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | m + 1 =>
    let prev := minCand b x n m
    if prev < m then prev else if allUpTo b x m n = 0 then n + 1 else m

private theorem minCand_spec (b : (ℕ × ℕ) × ℕ → Bool) (x n m : ℕ) (hm : m ≤ n + 1) :
    (minCand b x n m < m →
        allUpTo b x (minCand b x n m) n ≠ 0 ∧
        ∀ y' < minCand b x n m, allUpTo b x y' n = 0) ∧
      (∀ y < m, allUpTo b x y n ≠ 0 → minCand b x n m ≤ y) ∧
      (minCand b x n m < m ∨ minCand b x n m = n + 1) := by
  induction m with
  | zero => refine ⟨by omega, by omega, Or.inr rfl⟩
  | succ k ih =>
    obtain ⟨ih_lt, ih_le, ih_or⟩ := ih (Nat.le_of_succ_le hm)
    simp only [minCand]
    by_cases hlt : minCand b x n k < k
    · simp only [hlt, ite_true]
      refine ⟨fun _ ↦ ih_lt hlt, fun y hy hall ↦ ?_, Or.inl (Nat.lt_succ_of_lt hlt)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hyk | rfl
      · exact ih_le y hyk hall
      · exact le_of_lt hlt
    · simp only [hlt, ite_false]
      have hprev_eq : minCand b x n k = n + 1 := ih_or.resolve_left hlt
      have hnone : ∀ y' < k, allUpTo b x y' n = 0 := by
        intro y' hy'
        by_contra hne
        have hle := ih_le y' hy' hne
        omega
      by_cases hk : allUpTo b x k n = 0
      · simp only [hk, ite_true]
        refine ⟨fun hcontra ↦ by omega, fun y hy hall ↦ ?_, Or.inr trivial⟩
        exfalso
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hyk | rfl
        · exact hall (hnone y hyk)
        · exact hall hk
      · simp only [hk, ite_false]
        refine ⟨fun _ ↦ ⟨hk, hnone⟩, fun y hy hall ↦ ?_, Or.inl (Nat.lt_succ_self k)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hyk | rfl
        · exact False.elim (hall (hnone y hyk))
        · exact le_rfl

private theorem computable_minCand {b : (ℕ × ℕ) × ℕ → Bool} (hb : Computable b) :
    Computable₂ (fun xn : ℕ × ℕ ↦ minCand b xn.1 xn.2) := by
  have hall := computable_allUpTo hb
  have h0 : Computable (fun xn : ℕ × ℕ ↦ xn.2 + 1) := Computable.succ.comp Computable.snd
  have hs : Computable₂ (fun (xn : ℕ × ℕ) (mih : ℕ × ℕ) ↦
      if mih.2 < mih.1 then mih.2
      else if allUpTo b xn.1 mih.1 xn.2 = 0 then xn.2 + 1 else mih.1) := by
    have hlt : Computable (fun p : (ℕ × ℕ) × ℕ × ℕ ↦ decide (p.2.2 < p.2.1)) :=
      Primrec.nat_lt.decide.to_comp.comp
        (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)
    have heq0 : Computable (fun p : (ℕ × ℕ) × ℕ × ℕ ↦
        decide (allUpTo b p.1.1 p.2.1 p.1.2 = 0)) :=
      Primrec.eq.decide.to_comp.comp
        (hall.comp ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.fst))
        (Computable.const 0)
    have hinner := computable_ite heq0
      (Computable.succ.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd)
    have houter := computable_ite hlt (Computable.snd.comp Computable.snd) hinner
    exact houter.to₂.of_eq fun p ↦ by simp [decide_eq_true_eq]
  exact (computable_nat_rec h0 hs).of_eq fun p ↦ by
    induction p.2 with
    | zero => rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [ih]
      simp [minCand]

/-- Stage-$n$ candidate witness for `∃ y, ∀ z, b ((x, y), z) = true`. -/
private def candSeq (b : (ℕ × ℕ) × ℕ → Bool) (x n : ℕ) : ℕ :=
  minCand b x n (n + 1)

/-- Natural-number power-series coefficients encoding a $\Sigma^0_2$ predicate:
$a_x(0) = 0$ and $a_x(n + 1) = (n + 1)!$ whenever the candidate witness changes, else $0$. -/
private def sigma2SeriesCoeffNat (b : (ℕ × ℕ) × ℕ → Bool) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if candSeq b x (n + 1) = candSeq b x n then 0 else (n + 1).factorial

private theorem computable_sigma2SeriesCoeffNat {b : (ℕ × ℕ) × ℕ → Bool} (hb : Computable b) :
    Computable₂ (sigma2SeriesCoeffNat b) := by
  have hmin := computable_minCand hb
  have hcand : Computable (fun xn : ℕ × ℕ ↦ candSeq b xn.1 xn.2) :=
    hmin.comp Computable.id (Computable.succ.comp Computable.snd)
  have hcand_pred : Computable (fun xn : ℕ × ℕ ↦ candSeq b xn.1 (xn.2 - 1)) :=
    hcand.comp (Computable.fst.pair (Primrec.pred.to_comp.comp Computable.snd))
  have hstep := computable_ite
    (Primrec.eq.decide.to_comp.comp hcand hcand_pred)
    (Computable.const 0)
    (Primrec.nat_factorial.to_comp.comp Computable.snd)
  have h0 : Computable (fun xn : ℕ × ℕ ↦ decide (xn.2 = 0)) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  exact (computable_ite h0 (Computable.const 0) hstep).to₂.of_eq fun xn ↦ by
    cases xn.2 with
    | zero => simp [sigma2SeriesCoeffNat]
    | succ k => simp [sigma2SeriesCoeffNat]

private theorem sigma2SeriesCoeffNat_eventually_zero_of_exists {b : (ℕ × ℕ) × ℕ → Bool} {x : ℕ}
    (hex : ∃ y : ℕ, ∀ z : ℕ, b ((x, y), z) = true) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → sigma2SeriesCoeffNat b x n = 0 := by
  classical
  let y₀ : ℕ := Nat.find hex
  have hy₀ : ∀ z : ℕ, b ((x, y₀), z) = true := Nat.find_spec hex
  have hlt_false : ∀ y' < y₀, ∃ z : ℕ, b ((x, y'), z) = false := by
    intro y' hy'
    have hnot : ¬ ∀ z : ℕ, b ((x, y'), z) = true := Nat.find_min hex hy'
    push Not at hnot
    obtain ⟨z, hz⟩ := hnot
    exact ⟨z, Bool.eq_false_iff.mpr hz⟩
  let badZ : ℕ → ℕ := fun y' ↦ if h : y' < y₀ then Classical.choose (hlt_false y' h) else 0
  let M : ℕ := max y₀ ((Finset.range y₀).sup badZ)
  have hcand_const : ∀ n : ℕ, M ≤ n → candSeq b x n = y₀ := by
    intro n hn
    have hy₀_lt : y₀ < n + 1 := by
      have : y₀ ≤ M := le_max_left _ _
      omega
    have hall_y₀ : allUpTo b x y₀ n ≠ 0 :=
      (allUpTo_ne_zero_iff b x y₀ n).mpr fun z _ ↦ hy₀ z
    obtain ⟨hspec_lt, hspec_le, _⟩ := minCand_spec b x n (n + 1) le_rfl
    have hle : candSeq b x n ≤ y₀ := hspec_le y₀ hy₀_lt hall_y₀
    have hlt_n : candSeq b x n < n + 1 := lt_of_le_of_lt hle hy₀_lt
    have hall_c : allUpTo b x (candSeq b x n) n ≠ 0 := (hspec_lt hlt_n).1
    by_contra hne
    have hlt_y₀ : candSeq b x n < y₀ := lt_of_le_of_ne hle hne
    have hmem : candSeq b x n ∈ Finset.range y₀ := Finset.mem_range.mpr hlt_y₀
    have hbad_le : badZ (candSeq b x n) ≤ M :=
      (Finset.le_sup (f := badZ) hmem).trans (le_max_right _ _)
    have hbad_spec : b ((x, candSeq b x n), badZ (candSeq b x n)) = false := by
      simp only [badZ, hlt_y₀, dite_true]
      exact Classical.choose_spec (hlt_false (candSeq b x n) hlt_y₀)
    have htrue := (allUpTo_ne_zero_iff b x (candSeq b x n) n).mp hall_c
      (badZ (candSeq b x n)) (hbad_le.trans hn)
    rw [hbad_spec] at htrue
    exact Bool.false_ne_true htrue
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hk : M ≤ k := by omega
  simp [sigma2SeriesCoeffNat, hcand_const (k + 1) (Nat.le_succ_of_le hk), hcand_const k hk]

private theorem sigma2SeriesCoeffNat_frequently_factorial_of_not_exists {b : (ℕ × ℕ) × ℕ → Bool}
    {x : ℕ} (hnot : ¬ ∃ y : ℕ, ∀ z : ℕ, b ((x, y), z) = true) :
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ sigma2SeriesCoeffNat b x (n + 1) = (n + 1).factorial := by
  intro M
  by_contra hno
  push Not at hno
  have hconst_step : ∀ n : ℕ, M ≤ n → candSeq b x (n + 1) = candSeq b x n := by
    intro n hn
    have hne := hno n hn
    by_contra hdiff
    exact hne (by simp [sigma2SeriesCoeffNat, hdiff])
  have hconst : ∀ n : ℕ, M ≤ n → candSeq b x n = candSeq b x M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hconst_step k hk, ih]
  refine hnot ⟨candSeq b x M, fun z ↦ ?_⟩
  let n : ℕ := max M (max (candSeq b x M) z)
  have hMn : M ≤ n := le_max_left _ _
  have hyn : candSeq b x M ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hzn : z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hcn : candSeq b x n = candSeq b x M := hconst n hMn
  have hlt : candSeq b x n < n + 1 := by omega
  have hall : allUpTo b x (candSeq b x n) n ≠ 0 :=
    ((minCand_spec b x n (n + 1) le_rfl).1 hlt).1
  rw [hcn] at hall
  exact (allUpTo_ne_zero_iff b x (candSeq b x M) n).mp hall z hzn

private theorem not_powerSeriesConvergesAt_of_frequently_factorial {a : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hfreq : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a (n + 1) = ((n + 1).factorial : ℂ)) :
    ¬ PowerSeriesConvergesAt a z := by
  intro hconv
  have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖a n * z ^ n‖) atTop (nhds 0) := by
    simpa using hconv.tendsto_term_zero.norm
  have hinv_zero : Tendsto (fun n : ℕ ↦ (‖z‖⁻¹) ^ n / (n.factorial : ℝ)) atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (‖z‖⁻¹)
  have hsmall := (hinv_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (hnorm_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hsmall
  obtain ⟨n, hn, hfac⟩ := hfreq M
  obtain ⟨h1, h2⟩ := hM (n + 1) (Nat.le_succ_of_le hn)
  have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < ‖z‖ ^ (n + 1) := pow_pos hpos (n + 1)
  have hlt_one : (‖z‖⁻¹) ^ (n + 1) < ((n + 1).factorial : ℝ) := (div_lt_one hfact_pos).mp h1
  have hge_one : (1 : ℝ) < ((n + 1).factorial : ℝ) * ‖z‖ ^ (n + 1) := by
    have hmul := mul_lt_mul_of_pos_right hlt_one hpow_pos
    have hcancel : (‖z‖⁻¹) ^ (n + 1) * ‖z‖ ^ (n + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hpos), one_pow]
    rwa [hcancel] at hmul
  have hnorm_eq : ‖a (n + 1) * z ^ (n + 1)‖ = ((n + 1).factorial : ℝ) * ‖z‖ ^ (n + 1) := by
    rw [hfac, norm_mul, Complex.norm_natCast, norm_pow]
  linarith

/-- **Core $\emptyset''$-Reduction**: there exist uniform computable maps
`codeR codeC : ℕ → Nat.Partrec.Code` such that for every $x \in \mathbb{N}$, `codeR x` and `codeC x`
encode a computable real/complex power series $a_x$ whose convergence at $z = 1$, at some
$z \neq 0$, and at all $z \in \mathbb{C}$ are all equivalent to $x \in \emptyset''$
(`Set.jump^[2] ∅`). -/
theorem exists_sigma2_series_reduction :
    ∃ (codeR codeC : ℕ → Nat.Partrec.Code) (a : ℕ → ℕ → ℕ),
      Computable codeR ∧ Computable codeC ∧
      (∀ x : ℕ, IsRealSeriesCode (codeR x) (fun n ↦ (a x n : ℝ))) ∧
      (∀ x : ℕ, IsComplexSeriesCode (codeC x) (fun n ↦ (a x n : ℂ))) ∧
      (∀ x : ℕ,
        (x ∈ Set.jump^[2] (∅ : Set ℕ) ↔ RealSeriesConvergesAtOne (fun n ↦ (a x n : ℝ))) ∧
        (x ∈ Set.jump^[2] (∅ : Set ℕ) ↔ PowerSeriesConvergesAt (fun n ↦ (a x n : ℂ)) 1) ∧
        (x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
          ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (fun n ↦ (a x n : ℂ)) z) ∧
        (x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
          ∀ z : ℂ, PowerSeriesConvergesAt (fun n ↦ (a x n : ℂ)) z)) := by
  obtain ⟨q, hpi1, hq_spec⟩ := isSigma_succ_iff.mp (isSigma_succ_mem_iterate_jump (∅ : Set ℕ) 1)
  obtain ⟨r, hsig0, hr_spec⟩ := isPi_succ_iff.mp hpi1
  obtain ⟨b, hb_in, hb_spec⟩ := isSigma_zero_iff.mp hsig0
  have hb : Computable b := computableIn_empty_oracle_iff.mp hb_in
  have hmem_iff : ∀ x : ℕ, x ∈ Set.jump^[2] (∅ : Set ℕ) ↔ ∃ y : ℕ, ∀ z : ℕ, b ((x, y), z) = true :=
    fun x ↦ (hq_spec x).trans (exists_congr fun y ↦ (hr_spec (x, y)).trans
      (forall_congr' fun z ↦ (hb_spec ((x, y), z)).symm))
  have ha_comp : Computable₂ (fun x n : ℕ ↦ (sigma2SeriesCoeffNat b x n : ℚ)) :=
    (computable_rat_ofNat.comp (computable_sigma2SeriesCoeffNat hb)).to₂
  obtain ⟨codeR, hcodeR_comp, hcodeR⟩ := exists_computable_realSeriesCode_of_rat ha_comp
  obtain ⟨codeC, hcodeC_comp, hcodeC⟩ := exists_computable_complexSeriesCode_of_rat ha_comp
  refine ⟨codeR, codeC, sigma2SeriesCoeffNat b, hcodeR_comp, hcodeC_comp,
    fun x ↦ by convert hcodeR x using 1; ext n; simp,
    fun x ↦ by convert hcodeC x using 1; ext n; simp, fun x ↦ ?_⟩
  have hconv_all : x ∈ Set.jump^[2] (∅ : Set ℕ) →
      ∀ z : ℂ, PowerSeriesConvergesAt (fun n ↦ (sigma2SeriesCoeffNat b x n : ℂ)) z := by
    intro hx z
    obtain ⟨N₀, hN₀⟩ := sigma2SeriesCoeffNat_eventually_zero_of_exists ((hmem_iff x).mp hx)
    refine PowerSeriesConvergesAt.of_summable
      (summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ ?_)
    have hge : N₀ ≤ n := by simpa using hn
    simp [hN₀ n hge]
  have hnot_nz : x ∉ Set.jump^[2] (∅ : Set ℕ) →
      ∀ z : ℂ, z ≠ 0 → ¬ PowerSeriesConvergesAt (fun n ↦ (sigma2SeriesCoeffNat b x n : ℂ)) z := by
    intro hx z hz
    have hfreq := sigma2SeriesCoeffNat_frequently_factorial_of_not_exists
      (mt (hmem_iff x).mpr hx)
    exact not_powerSeriesConvergesAt_of_frequently_factorial hz
      fun M ↦ let ⟨n, hn, hfac⟩ := hfreq M; ⟨n, hn, by simp [hfac]⟩
  have h_all : x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
      ∀ z : ℂ, PowerSeriesConvergesAt (fun n ↦ (sigma2SeriesCoeffNat b x n : ℂ)) z :=
    ⟨hconv_all, fun h ↦ by_contra fun hx ↦ hnot_nz hx 1 one_ne_zero (h 1)⟩
  have h_nz : x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
      ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (fun n ↦ (sigma2SeriesCoeffNat b x n : ℂ)) z :=
    ⟨fun hx ↦ ⟨1, one_ne_zero, hconv_all hx 1⟩,
      fun ⟨z, hz, hcz⟩ ↦ by_contra fun hx ↦ hnot_nz hx z hz hcz⟩
  have h_oneC : x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
      PowerSeriesConvergesAt (fun n ↦ (sigma2SeriesCoeffNat b x n : ℂ)) 1 :=
    ⟨fun hx ↦ hconv_all hx 1, fun hc ↦ by_contra fun hx ↦ hnot_nz hx 1 one_ne_zero hc⟩
  have h_oneR : x ∈ Set.jump^[2] (∅ : Set ℕ) ↔
      RealSeriesConvergesAtOne (fun n ↦ (sigma2SeriesCoeffNat b x n : ℝ)) := by
    rw [realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one]
    convert h_oneC using 2
  exact ⟨h_oneR, h_oneC, h_nz, h_all⟩

end Papers.arxiv_2509_16270

end
