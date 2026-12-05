module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.SafetyLiveness
public import Papers.arxiv_2501_16088.Defs

import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Quantitative Safety, Safety Closure, Liveness, and Decomposition

This module formalizes the lattice-theoretic safety and liveness results from Section 2.1
(`sec:problems`, `main.tex:436-448`) of *Automating the Analysis of Quantitative Automata with
QuAK* (`arXiv:2501.16088`), together with the exact bridge to `Cslib.ωLanguage.IsSafety` /
`Cslib.ωLanguage.IsLiveness` and the safety of all `Inf`- and `DSum`-automata (Table 1):

* `safetyClosure Φ` is safe, dominates `Φ`, and is the least safety property bounding `Φ`
  from above (`isSafe_safetyClosure`, `le_safetyClosure`, `safetyClosure_le_of_isSafe`).
* `IsSafe Φ ↔ ∀ w, Φ w = safetyClosure Φ w` (`isSafe_iff_eq_safetyClosure`).
* `IsLive Φ ↔ ∀ w, Φ w < ⊤ → Φ w < safetyClosure Φ w` (`isLive_iff_lt_safetyClosure`).
* Every quantitative property decomposes pointwise as the infimum of its safety closure and a
  liveness property (`exists_safetyLiveness_decomposition`).
* Boolean specialization matches `Cslib.ωLanguage.IsSafety`, `Cslib.ωLanguage.closure`, and
  `Cslib.ωLanguage.IsLiveness`.
* Finite-state Kőnig's lemma (`exists_good_run_of_forall_prefix`) and proof that every
  nondeterministic `Inf`-automaton and every `DSum_λ`-automaton (`0 < λ < 1`) is safe
  (`isSafe_valInf`, `isSafe_valDSum`).
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

/-! ### Lattice-Theoretic Safety, Safety Closure, Liveness, and Decomposition -/

section LatticeTheory

variable {Sym D : Type*} [CompleteLattice D]

/-- Every quantitative property is bounded above by its safety closure. -/
theorem le_safetyClosure (Φ : QuantProperty Sym D) (w : ωSequence Sym) :
    Φ w ≤ safetyClosure Φ w := by
  rw [safetyClosure_eq]
  refine le_iInf fun u ↦ ?_
  have h : u.1 ++ω w.drop u.1.length = w := u.2.append_drop
  calc
    Φ w = Φ (u.1 ++ω w.drop u.1.length) := by rw [h]
    _ ≤ ⨆ w' : ωSequence Sym, Φ (u.1 ++ω w') :=
      le_iSup (fun w' : ωSequence Sym ↦ Φ (u.1 ++ω w')) (w.drop u.1.length)

/-- Monotonicity of `safetyClosure`. -/
theorem safetyClosure_mono {Φ Ψ : QuantProperty Sym D} (h : ∀ w, Φ w ≤ Ψ w) (w : ωSequence Sym) :
    safetyClosure Φ w ≤ safetyClosure Ψ w := by
  rw [safetyClosure_eq, safetyClosure_eq]
  exact iInf_mono fun u ↦ iSup_mono fun w' ↦ h (u.1 ++ω w')

/-- Prefix-extension supremum of `safetyClosure Φ` equals that of `Φ`. -/
theorem iSup_safetyClosure_eq (Φ : QuantProperty Sym D) (u : List Sym) :
    (⨆ w' : ωSequence Sym, safetyClosure Φ (u ++ω w')) =
      ⨆ w' : ωSequence Sym, Φ (u ++ω w') := by
  apply le_antisymm
  · refine iSup_le fun w' ↦ ?_
    rw [safetyClosure_eq]
    exact iInf_le_of_le ⟨u, isPrefix_append u w'⟩ le_rfl
  · exact iSup_mono fun w' ↦ le_safetyClosure Φ (u ++ω w')

/-- The safety closure `safetyClosure Φ` is always a safety property (`main.tex:439`). -/
theorem isSafe_safetyClosure (Φ : QuantProperty Sym D) : IsSafe (safetyClosure Φ) := by
  rw [isSafe_iff]
  intro w v hv
  rw [safetyClosure_eq, le_iInf_iff] at hv
  push Not at hv
  rcases hv with ⟨⟨u, hu⟩, hvu⟩
  refine ⟨u, hu, ?_⟩
  rwa [iSup_safetyClosure_eq]

/-- `safetyClosure Φ` is the least safety property bounding `Φ` from above (`main.tex:439`). -/
theorem safetyClosure_le_of_isSafe {Φ Ψ : QuantProperty Sym D}
    (hΨ : IsSafe Ψ) (hΦΨ : ∀ w, Φ w ≤ Ψ w) (w : ωSequence Sym) :
    safetyClosure Φ w ≤ Ψ w := by
  by_contra hnot
  obtain ⟨u, hu, hvu⟩ := (isSafe_iff Ψ).1 hΨ w (safetyClosure Φ w) hnot
  apply hvu
  calc
    safetyClosure Φ w ≤ ⨆ w' : ωSequence Sym, Φ (u ++ω w') := by
      rw [safetyClosure_eq]
      exact iInf_le_of_le ⟨u, hu⟩ le_rfl
    _ ≤ ⨆ w' : ωSequence Sym, Ψ (u ++ω w') :=
      iSup_mono fun w' ↦ hΦΨ (u ++ω w')

/-- A property is safe iff it coincides with its safety closure (`main.tex:440`). -/
theorem isSafe_iff_eq_safetyClosure (Φ : QuantProperty Sym D) :
    IsSafe Φ ↔ ∀ w : ωSequence Sym, Φ w = safetyClosure Φ w := by
  constructor
  · intro hSafe w
    exact le_antisymm (le_safetyClosure Φ w) (safetyClosure_le_of_isSafe hSafe (fun _ ↦ le_rfl) w)
  · intro heq
    have hfun : Φ = safetyClosure Φ := funext heq
    rw [hfun]
    exact isSafe_safetyClosure Φ

/-- Idempotence of `safetyClosure`. -/
theorem safetyClosure_idem (Φ : QuantProperty Sym D) (w : ωSequence Sym) :
    safetyClosure (safetyClosure Φ) w = safetyClosure Φ w :=
  ((isSafe_iff_eq_safetyClosure (safetyClosure Φ)).1 (isSafe_safetyClosure Φ) w).symm

/-- Characterization of quantitative liveness via strict inequality with `safetyClosure`
(equivalent to `main.tex:445` in every complete lattice). -/
theorem isLive_iff_lt_safetyClosure (Φ : QuantProperty Sym D) :
    IsLive Φ ↔ ∀ w : ωSequence Sym, Φ w < ⊤ → Φ w < safetyClosure Φ w := by
  constructor
  · intro hLive w hw
    obtain ⟨v, hnv, hv⟩ := (isLive_iff Φ).1 hLive w hw
    have hvle : v ≤ safetyClosure Φ w := by
      rw [safetyClosure_eq]
      exact le_iInf fun u ↦ hv u.1 u.2
    refine lt_of_le_of_ne (le_safetyClosure Φ w) fun heq ↦ hnv ?_
    rwa [heq]
  · intro hlt
    rw [isLive_iff]
    intro w hw
    refine ⟨safetyClosure Φ w, ?_, ?_⟩
    · intro hle
      exact not_lt_of_ge hle (hlt w hw)
    · intro u hu
      rw [safetyClosure_eq]
      exact iInf_le_of_le ⟨u, hu⟩ le_rfl

/-- If `safetyClosure Φ w = ⊤` for all `w`, then `Φ` is live. -/
theorem isLive_of_safetyClosure_eq_top {Φ : QuantProperty Sym D}
    (h : ∀ w : ωSequence Sym, safetyClosure Φ w = ⊤) : IsLive Φ := by
  rw [isLive_iff_lt_safetyClosure]
  intro w hw
  rwa [h w]

/-- Every quantitative property decomposes pointwise as the infimum of its safety closure and a
liveness property (`main.tex:448`). -/
theorem exists_safetyLiveness_decomposition (Φ : QuantProperty Sym D) :
    ∃ Ψ : QuantProperty Sym D, IsLive Ψ ∧ ∀ w : ωSequence Sym, Φ w = safetyClosure Φ w ⊓ Ψ w := by
  classical
  let Ψ : QuantProperty Sym D := fun w ↦ if Φ w = safetyClosure Φ w then ⊤ else Φ w
  have hΦΨ : ∀ w, Φ w ≤ Ψ w := fun w ↦ by
    dsimp [Ψ]
    split_ifs
    · exact le_top
    · exact le_rfl
  refine ⟨Ψ, ?_, ?_⟩
  · rw [isLive_iff_lt_safetyClosure]
    intro w hw
    have hne : Φ w ≠ safetyClosure Φ w := by
      intro heq
      dsimp [Ψ] at hw
      simp only [heq, ↓reduceIte] at hw
      exact lt_irrefl ⊤ hw
    have hΨw : Ψ w = Φ w := by
      dsimp [Ψ]
      exact ite_eq_right_iff.2 fun h ↦ absurd h hne
    rw [hΨw]
    exact lt_of_lt_of_le (lt_of_le_of_ne (le_safetyClosure Φ w) hne)
      (safetyClosure_mono hΦΨ w)
  · intro w
    dsimp [Ψ]
    split_ifs with heq
    · rw [inf_top_eq, heq]
    · rw [inf_eq_right.2 (le_safetyClosure Φ w)]

end LatticeTheory

/-! ### Boolean Specialization and Bridge to `Cslib.ωLanguage` -/

section BooleanBridge

variable {Sym : Type*}

/-- Topological closure in `Cslib.ωSequence` characterized by finite-prefix extensions. -/
private theorem mem_closure_ωSequence_iff (s : Set (ωSequence Sym)) (w : ωSequence Sym) :
    w ∈ closure s ↔ ∀ n : ℕ, ∃ w' : ωSequence Sym, w.take n ++ω w' ∈ s := by
  rw [mem_closure_iff]
  constructor
  · intro h n
    have hopen : IsOpen (w.cylinder n) := Cslib.ωSequence.isOpen_cylinder w n
    have hmem : w ∈ w.cylinder n := by
      rw [Cslib.ωSequence.cylinder_def]
      intro k _
      rfl
    obtain ⟨y, hyc, hys⟩ := h (w.cylinder n) hopen hmem
    rw [Cslib.ωSequence.cylinder_eq_prepend_range] at hyc
    rcases hyc with ⟨w', rfl⟩
    exact ⟨w', hys⟩
  · intro h o ho hwo
    obtain ⟨n, hn⟩ := (Cslib.ωSequence.isOpen_iff o).1 ho w hwo
    obtain ⟨w', hw'⟩ := h n
    exact ⟨w.take n ++ω w', hn w', hw'⟩

/-- For `D = Prop`, quantitative safety coincides with `Cslib.ωLanguage.IsSafety`. -/
theorem isSafe_prop_iff_cslib (Φ : QuantProperty Sym Prop) :
    IsSafe Φ ↔ Cslib.ωLanguage.IsSafety (ωLanguage.ofSet {w | Φ w}) := by
  rw [Cslib.ωLanguage.isSafety_iff, isSafe_iff]
  constructor
  · intro hSafe w hw
    have hnot : ¬ (True ≤ Φ w) := fun h ↦ hw (h trivial)
    obtain ⟨u, hu, hvu⟩ := hSafe w True hnot
    refine ⟨u.length, fun ys hys ↦ hvu ?_⟩
    have hmem : Φ (u ++ω ys) := by
      have heq : w.take u.length = u := (isPrefix_iff u w).1 hu
      have hys' : Φ (w.take u.length ++ω ys) := hys
      rwa [heq] at hys'
    exact le_iSup_of_le ys (fun _ ↦ hmem)
  · intro hSafe w v hnv
    have hv : v := by
      by_contra hnv'
      apply hnv
      intro h
      exact absurd h hnv'
    have hnot : w ∉ ωLanguage.ofSet {w | Φ w} := fun h ↦ hnv (fun _ ↦ h)
    obtain ⟨n, hn⟩ := hSafe w hnot
    refine ⟨w.take n, isPrefix_take n w, ?_⟩
    intro hle
    have hex : ∃ w' : ωSequence Sym, Φ (w.take n ++ω w') := by
      have := hle hv
      simpa [iSup_Prop_eq] using this
    rcases hex with ⟨w', hw'⟩
    exact hn w' hw'

/-- For `D = Prop`, quantitative `safetyClosure` coincides with `Cslib.ωLanguage.closure`. -/
theorem safetyClosure_prop_iff_cslib (Φ : QuantProperty Sym Prop) (w : ωSequence Sym) :
    safetyClosure Φ w ↔ w ∈ (ωLanguage.ofSet {w | Φ w}).closure := by
  have hcl : w ∈ (ωLanguage.ofSet {w | Φ w}).closure ↔
      ∀ n : ℕ, ∃ w' : ωSequence Sym, Φ (w.take n ++ω w') :=
    mem_closure_ωSequence_iff {w | Φ w} w
  rw [hcl, safetyClosure_eq]
  simp only [iInf_Prop_eq, iSup_Prop_eq]
  constructor
  · intro h n
    exact h ⟨w.take n, isPrefix_take n w⟩
  · rintro h ⟨u, hu⟩
    have heq : w.take u.length = u := (isPrefix_iff u w).1 hu
    simpa [heq] using h u.length

/-- For `D = Prop`, quantitative liveness coincides with `Cslib.ωLanguage.IsLiveness`. -/
theorem isLive_prop_iff_cslib (Φ : QuantProperty Sym Prop) :
    IsLive Φ ↔ Cslib.ωLanguage.IsLiveness (ωLanguage.ofSet {w | Φ w}) := by
  rw [Cslib.ωLanguage.isLiveness_iff, isLive_iff_lt_safetyClosure]
  constructor
  · intro h w n
    by_cases hΦ : Φ w
    · refine ⟨w.drop n, ?_⟩
      change Φ (w.take n ++ω w.drop n)
      rwa [take_append_drop_eq]
    · have hlt : Φ w < (⊤ : Prop) := lt_of_le_of_ne le_top (fun heq ↦ hΦ (heq.symm ▸ trivial))
      have hsc : safetyClosure Φ w := by
        have hlt' := h w hlt
        by_contra hnot
        have hle : safetyClosure Φ w ≤ Φ w := fun h' ↦ absurd h' hnot
        exact not_lt_of_ge hle hlt'
      have hcl := (safetyClosure_prop_iff_cslib Φ w).1 hsc
      exact (mem_closure_ωSequence_iff {w | Φ w} w).1 hcl n
  · intro h w hw
    have hnotΦ : ¬ Φ w := fun hΦ ↦ not_le_of_gt hw (fun _ ↦ hΦ)
    have hsc : safetyClosure Φ w := by
      rw [safetyClosure_prop_iff_cslib]
      exact (mem_closure_ωSequence_iff {w | Φ w} w).2 (fun n ↦ h w n)
    exact lt_of_le_of_ne (fun h' ↦ absurd h' hnotΦ) (fun heq ↦ hnotΦ (heq ▸ hsc))

end BooleanBridge

/-! ### Finite-State Kőnig's Lemma and Safety of `Inf`- and `DSum`-Automata -/

section AutomatonSafety

variable {Sym Q : Type*}

/-- A finite `P`-admissible path of length `m` starting at `q` along an infinite word `w`. -/
def HasGoodPrefix (A : QuantAutomaton Sym Q) (P : Q → Sym → ℚ → Q → Prop)
    (w : ωSequence Sym) (k : ℕ) (q : Q) : ℕ → Prop
  | 0 => True
  | m + 1 =>
    ∃ x q', (x, q') ∈ A.trans q (w k) ∧ P q (w k) x q' ∧ HasGoodPrefix A P w (k + 1) q' m

/-- Base case of `HasGoodPrefix`. -/
@[simp]
theorem hasGoodPrefix_zero (A : QuantAutomaton Sym Q) (P : Q → Sym → ℚ → Q → Prop)
    (w : ωSequence Sym) (k : ℕ) (q : Q) :
    HasGoodPrefix A P w k q 0 ↔ True :=
  Iff.rfl

/-- Inductive step of `HasGoodPrefix`. -/
theorem hasGoodPrefix_succ (A : QuantAutomaton Sym Q) (P : Q → Sym → ℚ → Q → Prop)
    (w : ωSequence Sym) (k : ℕ) (q : Q) (m : ℕ) :
    HasGoodPrefix A P w k q (m + 1) ↔
      ∃ x q', (x, q') ∈ A.trans q (w k) ∧ P q (w k) x q' ∧ HasGoodPrefix A P w (k + 1) q' m :=
  Iff.rfl

/-- Extracting a `HasGoodPrefix` witness from an infinite run whose transitions satisfy `P`. -/
theorem hasGoodPrefix_of_run {A : QuantAutomaton Sym Q} {P : Q → Sym → ℚ → Q → Prop}
    {w : ωSequence Sym} (ρ : Run A w)
    (hP : ∀ i, P (ρ.states i) (w i) (ρ.weights i) (ρ.states (i + 1))) (k m : ℕ) :
    HasGoodPrefix A P w k (ρ.states k) m := by
  induction m generalizing k with
  | zero => trivial
  | succ m ih =>
    exact ⟨ρ.weights k, ρ.states (k + 1), ρ.step k, hP k, ih (k + 1)⟩

/-- Monotonicity of `HasGoodPrefix` in the length parameter `m`. -/
theorem HasGoodPrefix.mono {A : QuantAutomaton Sym Q} {P : Q → Sym → ℚ → Q → Prop}
    {w : ωSequence Sym} {k : ℕ} {q : Q} {m₁ m₂ : ℕ}
    (h : HasGoodPrefix A P w k q m₂) (hle : m₁ ≤ m₂) : HasGoodPrefix A P w k q m₁ := by
  induction m₁ generalizing k q m₂ with
  | zero => trivial
  | succ n ih =>
    cases m₂ with
    | zero => omega
    | succ m₂' =>
      rcases h with ⟨x, q', htr, hP, hrest⟩
      exact ⟨x, q', htr, hP, ih hrest (Nat.le_of_succ_le_succ hle)⟩

/-- Finite-branching Kőnig's lemma for quantitative automata: if from `A.init` there exist
arbitrarily long `P`-admissible prefixes along `w`, then there is an infinite run on `w`
whose every transition satisfies `P`. -/
theorem exists_good_run_of_forall_prefix (A : QuantAutomaton Sym Q)
    (P : Q → Sym → ℚ → Q → Prop) (w : ωSequence Sym)
    (h : ∀ m : ℕ, HasGoodPrefix A P w 0 A.init m) :
    ∃ ρ : Run A w, ∀ i : ℕ, P (ρ.states i) (w i) (ρ.weights i) (ρ.states (i + 1)) := by
  classical
  let CanExt : ℕ → Q → Prop := fun k q ↦ ∀ m : ℕ, HasGoodPrefix A P w k q m
  have hstep_ext : ∀ k q, CanExt k q →
      ∃ p : ℚ × Q, p ∈ A.trans q (w k) ∧ P q (w k) p.1 p.2 ∧ CanExt (k + 1) p.2 := by
    intro k q hq
    by_contra hno
    push Not at hno
    have hfail : ∀ p : ℚ × Q, p ∈ A.trans q (w k) → P q (w k) p.1 p.2 →
        ∃ m : ℕ, ¬ HasGoodPrefix A P w (k + 1) p.2 m := fun p hp hP ↦ by
      have := hno p hp hP
      dsimp [CanExt] at this
      push Not at this
      exact this
    let bound : ℚ × Q → ℕ := fun p ↦
      if h1 : p ∈ A.trans q (w k) ∧ P q (w k) p.1 p.2 then
        (hfail p h1.1 h1.2).choose
      else 0
    let M : ℕ := (A.trans q (w k)).sup bound
    obtain ⟨x, q', htr, hP, hrest⟩ := hq (M + 1)
    have hle : bound (x, q') ≤ M := Finset.le_sup (f := bound) htr
    have hspec : ¬ HasGoodPrefix A P w (k + 1) q' (bound (x, q')) := by
      have hb_eq : bound (x, q') = (hfail (x, q') htr hP).choose := by
        simp only [bound, htr, hP, and_self, ↓reduceDIte]
      rw [hb_eq]
      exact (hfail (x, q') htr hP).choose_spec
    exact hspec (hrest.mono hle)
  let recState : (k : ℕ) → { q : Q // CanExt k q } := Nat.rec
    ⟨A.init, h⟩
    (fun k cur ↦
      let hch := hstep_ext k cur.1 cur.2
      ⟨hch.choose.2, hch.choose_spec.2.2⟩)
  let wt : ℕ → ℚ := fun k ↦ (hstep_ext k (recState k).1 (recState k).2).choose.1
  have htr_all : ∀ k, (wt k, (recState (k + 1)).1) ∈ A.trans (recState k).1 (w k) ∧
      P (recState k).1 (w k) (wt k) (recState (k + 1)).1 := fun k ↦ by
    have hs := (hstep_ext k (recState k).1 (recState k).2).choose_spec
    exact ⟨hs.1, hs.2.1⟩
  refine ⟨⟨⟨fun k ↦ (recState k).1⟩, ⟨wt⟩, rfl, fun k ↦ (htr_all k).1⟩, fun k ↦ (htr_all k).2⟩

/-- Concatenating a finite prefix run of length `n` on `w.take n` with any tail word `w'`
yields a valid infinite run agreeing with the prefix on the first `n` steps. -/
theorem exists_run_extending_prefix (A : QuantAutomaton Sym Q)
    (w : ωSequence Sym) {n : ℕ} (qs : Fin (n + 1) → Q) (xs : Fin n → ℚ)
    (h0 : qs 0 = A.init)
    (hstep : ∀ i : Fin n, (xs i, qs i.succ) ∈ A.trans (qs i.castSucc) (w i.1))
    (w' : ωSequence Sym) :
    ∃ ρ : Run A (w.take n ++ω w'),
      (∀ i : Fin n, ρ.weights i.1 = xs i) ∧
      (∀ i : Fin (n + 1), ρ.states i.1 = qs i) := by
  obtain ⟨ρtail⟩ := (A.withInit (qs ⟨n, Nat.lt_succ_self n⟩)).nonempty_run w'
  let st : ℕ → Q := fun i ↦
    if hi : i ≤ n then qs ⟨i, Nat.lt_succ_of_le hi⟩ else ρtail.states (i - n)
  let wt : ℕ → ℚ := fun i ↦ if hi : i < n then xs ⟨i, hi⟩ else ρtail.weights (i - n)
  have hst_le : ∀ {i : ℕ} (hi : i ≤ n), st i = qs ⟨i, Nat.lt_succ_of_le hi⟩ := fun {i} hi ↦ by
    simp only [st, hi, ↓reduceDIte]
  have hst_gt : ∀ {i : ℕ} (hi : n < i), st i = ρtail.states (i - n) := fun {i} hi ↦ by
    have hnot : ¬ i ≤ n := not_le.2 hi
    simp only [st, hnot, ↓reduceDIte]
  have hwt_lt : ∀ {i : ℕ} (hi : i < n), wt i = xs ⟨i, hi⟩ := fun {i} hi ↦ by
    simp only [wt, hi, ↓reduceDIte]
  have hwt_ge : ∀ {i : ℕ} (hi : n ≤ i), wt i = ρtail.weights (i - n) := fun {i} hi ↦ by
    have hnot : ¬ i < n := not_lt.2 hi
    simp only [wt, hnot, ↓reduceDIte]
  have hinit : st 0 = A.init := by
    rw [hst_le (Nat.zero_le n)]
    exact h0
  have hstep_all : ∀ i, (wt i, st (i + 1)) ∈ A.trans (st i) ((w.take n ++ω w') i) := by
    intro i
    by_cases hi : i < n
    · have hlen : i < (w.take n).length := by rwa [length_take_eq]
      rw [appendωSequence_get_lt _ _ hlen, getElem_take_eq,
        hwt_lt hi, hst_le (le_of_lt hi), hst_le hi]
      exact hstep ⟨i, hi⟩
    · push Not at hi
      have hlen : (w.take n).length ≤ i := by rwa [length_take_eq]
      rw [appendωSequence_get_ge _ _ hlen, length_take_eq, hwt_ge hi]
      have hi1 : n < i + 1 := Nat.lt_succ_of_le hi
      rw [hst_gt hi1]
      by_cases heq : i = n
      · subst heq
        rw [hst_le le_rfl, Nat.sub_self]
        have hst0 : ρtail.states 0 = qs ⟨i, Nat.lt_succ_self i⟩ := by
          simpa using ρtail.init_eq
        have h1 : i + 1 - i = 1 := by omega
        rw [h1]
        have hs0 := ρtail.step 0
        rw [A.withInit_trans, hst0] at hs0
        exact hs0
      · have hgt : n < i := lt_of_le_of_ne hi (Ne.symm heq)
        rw [hst_gt hgt]
        have h1 : i + 1 - n = (i - n) + 1 := by omega
        rw [h1]
        simpa using ρtail.step (i - n)
  refine ⟨⟨⟨st⟩, ⟨wt⟩, hinit, hstep_all⟩, ?_, ?_⟩
  · intro i
    exact hwt_lt i.2
  · intro i
    exact hst_le (Nat.le_of_lt_succ i.2)

/-- Every nondeterministic `Inf`-automaton is safe (Table 1, `main.tex:408,415`). -/
theorem isSafe_valInf [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q) :
    IsSafe (A.toProperty valInf (valBoundedOn_six A).1) := by
  classical
  have hb := (valBoundedOn_six A).1
  rw [isSafe_iff]
  intro w v hnv
  cases hv : v.1 with
  | top =>
    exfalso
    have hle : (⊤ : EReal) ≤ (A.topVal valInf : EReal) := by
      rw [← hv]; exact v.2
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  | bot =>
    exfalso
    apply hnv
    change v.1 ≤ (A.toProperty valInf hb w).1
    rw [hv]
    exact bot_le
  | coe r =>
    have hr : A.val valInf w < r := by
      have hnot : ¬ (r : EReal) ≤ (A.val valInf w : EReal) := by
        intro hle
        apply hnv
        change v.1 ≤ (A.toProperty valInf hb w).1
        rw [hv, A.coe_toProperty]
        exact hle
      exact not_le.1 (fun h ↦ hnot (EReal.coe_le_coe_iff.2 h))
    let P : Q → Sym → ℚ → Q → Prop := fun _ _ x _ ↦ r ≤ (x : ℝ)
    have hnotall : ¬ ∀ m : ℕ, HasGoodPrefix A P w 0 A.init m := by
      intro hall
      obtain ⟨ρ, hρ⟩ := exists_good_run_of_forall_prefix A P w hall
      have hge : r ≤ valInf ρ.weights := le_valInf fun i ↦ hρ i
      have hle := A.le_val_of_run hb ρ
      linarith
    push Not at hnotall
    rcases hnotall with ⟨N, hN⟩
    refine ⟨w.take N, isPrefix_take N w, ?_⟩
    let below : Finset ℚ := A.weightSet.filter fun x ↦ (x : ℝ) < r
    have hrun_lt : ∀ (w' : ωSequence Sym) (ρ : Run A (w.take N ++ω w')),
        ∃ i < N, (ρ.weights i : ℝ) < r := by
      intro w' ρ
      by_contra hno
      push Not at hno
      apply hN
      have haux : ∀ k ≤ N, HasGoodPrefix A P w k (ρ.states k) (N - k) := by
        intro k hk
        induction hrem : N - k generalizing k with
        | zero => trivial
        | succ m ih =>
          have hklt : k < N := by omega
          have hlen : k < (w.take N).length := by rwa [length_take_eq]
          have htr := ρ.step k
          rw [appendωSequence_get_lt _ _ hlen, getElem_take_eq] at htr
          exact ⟨ρ.weights k, ρ.states (k + 1), htr, hno k hklt, ih (k + 1) (by omega) (by omega)⟩
      simpa [ρ.init_eq] using haux 0 (Nat.zero_le N)
    obtain ⟨w₀⟩ : Nonempty (ωSequence Sym) := ⟨ωSequence.const (Classical.arbitrary Sym)⟩
    obtain ⟨ρ₀⟩ := A.nonempty_run (w.take N ++ω w₀)
    obtain ⟨i₀, _, hi₀⟩ := hrun_lt w₀ ρ₀
    have hbelow_ne : below.Nonempty :=
      ⟨ρ₀.weights i₀, Finset.mem_filter.2 ⟨ρ₀.weight_mem_weightSet i₀, hi₀⟩⟩
    let r' : ℚ := below.max' hbelow_ne
    have hr'_lt : (r' : ℝ) < r := (Finset.mem_filter.1 (Finset.max'_mem below hbelow_ne)).2
    have hsup_le : (⨆ w' : ωSequence Sym, A.toProperty valInf hb (w.take N ++ω w') :
        AutomatonDomain (A.topVal valInf)).1 ≤ ((r' : ℝ) : EReal) := by
      rw [Set.Iic.coe_iSup]
      refine iSup_le fun w' ↦ ?_
      rw [A.coe_toProperty]
      refine EReal.coe_le_coe_iff.2 ?_
      refine A.val_le_of_forall_run fun ρ ↦ ?_
      obtain ⟨i, _, hi⟩ := hrun_lt w' ρ
      have hmem : ρ.weights i ∈ below :=
        Finset.mem_filter.2 ⟨ρ.weight_mem_weightSet i, hi⟩
      have hle_r' : (ρ.weights i : ℝ) ≤ (r' : ℝ) := by
        exact_mod_cast Finset.le_max' below (ρ.weights i) hmem
      exact le_trans (valInf_le_get (fun n ↦ (ρ.weight_bounds n).1) i) hle_r'
    intro hle
    have hle' : (r : EReal) ≤ ((r' : ℝ) : EReal) := by
      have hvle : v.1 ≤ (⨆ w' : ωSequence Sym, A.toProperty valInf hb (w.take N ++ω w')).1 := hle
      rw [hv] at hvle
      exact le_trans hvle hsup_le
    exact not_lt_of_ge (EReal.coe_le_coe_iff.1 hle') hr'_lt

/-- Safety closure of any `Inf`-automaton equals the automaton itself. -/
theorem safetyClosure_eq_self_valInf [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (w : ωSequence Sym) :
    realSafetyClosure (A.val valInf) w = A.val valInf w := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hb := (valBoundedOn_six A).1
  have heq := (isSafe_iff_eq_safetyClosure _).1 (isSafe_valInf A) w
  have hcoe : ((A.toProperty valInf hb w : AutomatonDomain (A.topVal valInf)) : EReal) =
      ((safetyClosure (A.toProperty valInf hb) w : AutomatonDomain (A.topVal valInf)) : EReal) :=
    congrArg Subtype.val heq
  rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
  exact (EReal.coe_eq_coe_iff.1 hcoe).symm

/-- Every nondeterministic `DSum_λ`-automaton (`0 < λ < 1`) is safe
(Table 1, `main.tex:408,415`). -/
theorem isSafe_valDSum [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsSafe (A.toProperty (valDSum lam) (valBoundedOn_dsum A h0 h1)) := by
  have hb := valBoundedOn_dsum A h0 h1
  have hr0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_of_lt h0
  have hr1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  have h1m : (0 : ℝ) < 1 - (lam : ℝ) := sub_pos.2 hr1
  rw [isSafe_iff]
  intro w v hnv
  cases hv : v.1 with
  | top =>
    exfalso
    have hle : (⊤ : EReal) ≤ (A.topVal (valDSum lam) : EReal) := by
      rw [← hv]; exact v.2
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  | bot =>
    exfalso
    apply hnv
    change v.1 ≤ (A.toProperty (valDSum lam) hb w).1
    rw [hv]
    exact bot_le
  | coe r =>
    have hr : A.val (valDSum lam) w < r := by
      have hnot : ¬ (r : EReal) ≤ (A.val (valDSum lam) w : EReal) := by
        intro hle
        apply hnv
        change v.1 ≤ (A.toProperty (valDSum lam) hb w).1
        rw [hv, A.coe_toProperty]
        exact hle
      exact not_le.1 (fun h ↦ hnot (EReal.coe_le_coe_iff.2 h))
    let ε : ℝ := (r - A.val (valDSum lam) w) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let span : ℝ := (A.maxWeight : ℝ) - (A.minWeight : ℝ)
    have hspan0 : 0 ≤ span := by
      dsimp [span]
      have hle' : (A.minWeight : ℝ) ≤ (A.maxWeight : ℝ) := by
        exact_mod_cast A.minWeight_le_maxWeight
      linarith
    have hpow_zero :
        Tendsto (fun n : ℕ ↦ (lam : ℝ) ^ n * (span / (1 - (lam : ℝ)))) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (span / (1 - (lam : ℝ)))
      simpa using this
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow_zero ε hε
    have htail_lt : (lam : ℝ) ^ N * (span / (1 - (lam : ℝ))) < ε := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 N)
        (div_nonneg hspan0 (le_of_lt h1m)))] at hdist
      exact hdist
    refine ⟨w.take N, isPrefix_take N w, ?_⟩
    have hsup_le : (⨆ w' : ωSequence Sym, A.toProperty (valDSum lam) hb (w.take N ++ω w') :
        AutomatonDomain (A.topVal (valDSum lam))).1 ≤
        ((A.val (valDSum lam) w + ε : ℝ) : EReal) := by
      rw [Set.Iic.coe_iSup]
      refine iSup_le fun w' ↦ ?_
      rw [A.coe_toProperty]
      refine EReal.coe_le_coe_iff.2 ?_
      refine A.val_le_of_forall_run fun ρ' ↦ ?_
      have hpref : ∀ i : Fin N,
          (ρ'.weights i.1, ρ'.states i.succ.1) ∈ A.trans (ρ'.states i.castSucc.1) (w i.1) := by
        intro i
        have htr := ρ'.step i.1
        have hlen : i.1 < (w.take N).length := by rw [length_take_eq]; exact i.2
        rwa [appendωSequence_get_lt _ _ hlen, getElem_take_eq] at htr
      obtain ⟨ρ₀, hρw, _⟩ := exists_run_extending_prefix A w
        (fun i : Fin (N + 1) ↦ ρ'.states i.1) (fun i : Fin N ↦ ρ'.weights i.1)
        ρ'.init_eq hpref (w.drop N)
      let ρ : Run A w := ⟨ρ₀.states, ρ₀.weights, ρ₀.init_eq, fun i ↦ by
        have heq : (w.take N ++ω w.drop N) i = w i :=
          congrArg (fun s : ωSequence Sym ↦ s i) (take_append_drop_eq N w)
        exact heq ▸ ρ₀.step i⟩
      have hsum_ρ' := summable_valDSum h0 h1
        (fun i ↦ (ρ'.weight_bounds i).1) (fun i ↦ (ρ'.weight_bounds i).2)
      have hsum_ρ := summable_valDSum h0 h1
        (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2)
      have hdiff_eq : valDSum lam ρ'.weights - valDSum lam ρ.weights =
          ∑' k : ℕ, (lam : ℝ) ^ (k + N) * ((ρ'.weights (k + N) : ℝ) - (ρ.weights (k + N) : ℝ)) := by
        rw [valDSum_eq, valDSum_eq]
        rw [← hsum_ρ'.sum_add_tsum_nat_add N, ← hsum_ρ.sum_add_tsum_nat_add N]
        have hfin_eq : ∑ i ∈ Finset.range N, (lam : ℝ) ^ i * (ρ'.weights i : ℝ) =
            ∑ i ∈ Finset.range N, (lam : ℝ) ^ i * (ρ.weights i : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hρw ⟨i, Finset.mem_range.1 hi⟩]
        rw [hfin_eq]
        have hsub : (∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ'.weights (k + N) : ℝ)) -
            (∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ.weights (k + N) : ℝ)) =
            ∑' k : ℕ, ((lam : ℝ) ^ (k + N) * (ρ'.weights (k + N) : ℝ) -
              (lam : ℝ) ^ (k + N) * (ρ.weights (k + N) : ℝ)) := by
          exact ((hsum_ρ'.comp_injective (add_left_injective N)).tsum_sub
            (hsum_ρ.comp_injective (add_left_injective N))).symm
        have hsub' : (∑ i ∈ Finset.range N, (lam : ℝ) ^ i * (ρ.weights i : ℝ) +
            ∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ'.weights (k + N) : ℝ)) -
            (∑ i ∈ Finset.range N, (lam : ℝ) ^ i * (ρ.weights i : ℝ) +
            ∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ.weights (k + N) : ℝ)) =
            (∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ'.weights (k + N) : ℝ)) -
            (∑' k : ℕ, (lam : ℝ) ^ (k + N) * (ρ.weights (k + N) : ℝ)) := by ring
        rw [hsub', hsub]
        refine tsum_congr fun k ↦ by ring
      have htail_le : valDSum lam ρ'.weights - valDSum lam ρ.weights ≤
          (lam : ℝ) ^ N * (span / (1 - (lam : ℝ))) := by
        rw [hdiff_eq]
        have hg := summable_geometric_of_lt_one hr0 hr1
        have hdom : Summable (fun k : ℕ ↦ (lam : ℝ) ^ (k + N) * span) := by
          have : (fun k : ℕ ↦ (lam : ℝ) ^ (k + N) * span) =
              fun k : ℕ ↦ (lam : ℝ) ^ k * ((lam : ℝ) ^ N * span) := by
            ext k; rw [pow_add]; ring
          rw [this]
          exact hg.mul_right _
        have hterm_sum : Summable (fun k : ℕ ↦
            (lam : ℝ) ^ (k + N) * ((ρ'.weights (k + N) : ℝ) - (ρ.weights (k + N) : ℝ))) := by
          have : (fun k : ℕ ↦
              (lam : ℝ) ^ (k + N) * ((ρ'.weights (k + N) : ℝ) - (ρ.weights (k + N) : ℝ))) =
              fun k : ℕ ↦ (lam : ℝ) ^ (k + N) * (ρ'.weights (k + N) : ℝ) -
                (lam : ℝ) ^ (k + N) * (ρ.weights (k + N) : ℝ) := by
            ext k; ring
          rw [this]
          exact (hsum_ρ'.comp_injective (add_left_injective N)).sub
            (hsum_ρ.comp_injective (add_left_injective N))
        have hle := Summable.tsum_le_tsum (fun k ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 (k + N))
          have h1' := (ρ'.weight_bounds (k + N)).2
          have h2' := (ρ.weight_bounds (k + N)).1
          dsimp [span]; linarith) hterm_sum hdom
        have heval : (∑' k : ℕ, (lam : ℝ) ^ (k + N) * span) =
            (lam : ℝ) ^ N * (span / (1 - (lam : ℝ))) := by
          have : (fun k : ℕ ↦ (lam : ℝ) ^ (k + N) * span) =
              fun k : ℕ ↦ (lam : ℝ) ^ k * ((lam : ℝ) ^ N * span) := by
            ext k; rw [pow_add]; ring
          rw [this, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
          ring
        linarith
      have hρ_le := A.le_val_of_run hb ρ
      linarith
    intro hle
    have hvle : v.1 ≤ (⨆ w' : ωSequence Sym, A.toProperty (valDSum lam) hb (w.take N ++ω w')).1 :=
      hle
    rw [hv] at hvle
    have hle' := EReal.coe_le_coe_iff.1 (le_trans hvle hsup_le)
    dsimp [ε] at hle'
    linarith

/-- Safety closure of any `DSum_λ`-automaton (`0 < λ < 1`) equals the automaton itself. -/
theorem safetyClosure_eq_self_valDSum [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) (w : ωSequence Sym) :
    realSafetyClosure (A.val (valDSum lam)) w = A.val (valDSum lam) w := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hb := valBoundedOn_dsum A h0 h1
  have heq := (isSafe_iff_eq_safetyClosure _).1 (isSafe_valDSum A h0 h1) w
  have hcoe : ((A.toProperty (valDSum lam) hb w :
        AutomatonDomain (A.topVal (valDSum lam))) : EReal) =
      ((safetyClosure (A.toProperty (valDSum lam) hb) w :
        AutomatonDomain (A.topVal (valDSum lam))) : EReal) :=
    congrArg Subtype.val heq
  rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
  exact (EReal.coe_eq_coe_iff.1 hcoe).symm

end AutomatonSafety

end Papers.arxiv_2501_16088
