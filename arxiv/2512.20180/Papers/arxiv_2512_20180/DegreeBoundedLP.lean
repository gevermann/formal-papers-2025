module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.Properties
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# LP Extreme-Point Rank and Laminar Uncrossing for Degree-Bounded Proper Covers

First half of our self-contained proof of the `(2, +2)` degree-bounded proper set-family
edge-cover theorem (used in Algorithm `alg:ptp` and Lemma `l:GP2P`, `main.tex:736-780`).
Establishes:

* Compactness of the degree-bounded cut-covering LP relaxation `LPFeas`.
* The extreme-point rank theorem (`exists_basic_optimal`): existence of an optimal solution whose
  tight constraint vectors span `E → ℝ`.
* Submodular and posi-modular uncrossing (`exists_laminar_tight_basis`): existence of a linearly
  independent laminar basis of tight cuts avoiding the degree-bounded vertex `s`.

## Main definitions

* `cutVec`, `starVec`, `lpObj`, `dotE`, `LPFeas`, `tightVecs`.
* `Crosses`, `IsLaminar`.

## Main results

* `exists_basic_optimal`: basic LP optimal solution with full-rank tight constraints.
* `exists_laminar_tight_basis`: linearly independent laminar tight-cut basis avoiding `s`.
-/

namespace Papers.arxiv_2512_20180

public section

section DegreeBoundedLP

variable {V : Type*}

/-- Cut indicator vector `χ_A` restricted to an edge subset `E`. -/
noncomputable def cutVec (E : Finset (Sym2 V)) (A : Finset V) (e : E) : ℝ := by
  classical
  exact if EdgeCoversSet e.1 A then 1 else 0

/-- Vertex-star indicator vector `χ_s` restricted to an edge subset `E`. -/
noncomputable def starVec (E : Finset (Sym2 V)) (s : V) (e : E) : ℝ := by
  classical
  exact if s ∈ e.1 then 1 else 0

/-- Linear objective `∑ e : E, c e * x e`. -/
def lpObj (c : Sym2 V → ℝ) (E : Finset (Sym2 V)) (x : E → ℝ) : ℝ :=
  ∑ e : E, c e.1 * x e

/-- Dot product `∑ e : E, u e * v e`. -/
def dotE (E : Finset (Sym2 V)) (u v : E → ℝ) : ℝ :=
  ∑ e : E, u e * v e

/-- LP relaxation for covering `ℱ` using edges from `E`, with an optional degree bound `b` at
vertex `s`. -/
def LPFeas (ℱ : Set (Finset V)) (E : Finset (Sym2 V)) (s : V) (active : Bool) (b : ℕ) :
    Set (E → ℝ) :=
  {x | (∀ e : E, 0 ≤ x e ∧ x e ≤ 1) ∧
       (∀ A ∈ ℱ, 1 ≤ ∑ e : E, cutVec E A e * x e) ∧
       (active = true → ∑ e : E, starVec E s e * x e ≤ (b : ℝ))}

/-- Tight constraint vectors at `x ∈ LPFeas ℱ E s active b`. -/
def tightVecs [DecidableEq V] (ℱ : Set (Finset V)) (E : Finset (Sym2 V)) (s : V)
    (active : Bool) (b : ℕ) (x : E → ℝ) : Set (E → ℝ) :=
  {v | (∃ e : E, (x e = 0 ∨ x e = 1) ∧ v = Pi.single e 1) ∨
       (∃ A ∈ ℱ, dotE E (cutVec E A) x = 1 ∧ v = cutVec E A) ∨
       (active = true ∧ dotE E (starVec E s) x = (b : ℝ) ∧ v = starVec E s)}

theorem cutVec_eq_one {E : Finset (Sym2 V)} {A : Finset V} {e : E}
    (h : EdgeCoversSet e.1 A) : cutVec E A e = 1 := by
  classical simp [cutVec, h]

theorem cutVec_eq_zero {E : Finset (Sym2 V)} {A : Finset V} {e : E}
    (h : ¬ EdgeCoversSet e.1 A) : cutVec E A e = 0 := by
  classical simp [cutVec, h]

theorem starVec_eq_one {E : Finset (Sym2 V)} {s : V} {e : E} (h : s ∈ e.1) :
    starVec E s e = 1 := by
  classical simp [starVec, h]

theorem starVec_eq_zero {E : Finset (Sym2 V)} {s : V} {e : E} (h : s ∉ e.1) :
    starVec E s e = 0 := by
  classical simp [starVec, h]

theorem lpObj_eq_sum (c : Sym2 V → ℝ) (E : Finset (Sym2 V)) (x : E → ℝ) :
    lpObj c E x = ∑ e : E, c e.1 * x e := by rfl

theorem dotE_eq_sum (E : Finset (Sym2 V)) (u v : E → ℝ) :
    dotE E u v = ∑ e : E, u e * v e := by rfl

theorem mem_lpFeas_iff {ℱ : Set (Finset V)} {E : Finset (Sym2 V)} {s : V}
    {active : Bool} {b : ℕ} {x : E → ℝ} :
    x ∈ LPFeas ℱ E s active b ↔
      (∀ e : E, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ A ∈ ℱ, 1 ≤ ∑ e : E, cutVec E A e * x e) ∧
      (active = true → ∑ e : E, starVec E s e * x e ≤ (b : ℝ)) := Iff.rfl

theorem mem_tightVecs_iff [DecidableEq V] {ℱ : Set (Finset V)} {E : Finset (Sym2 V)} {s : V}
    {active : Bool} {b : ℕ} {x v : E → ℝ} :
    v ∈ tightVecs ℱ E s active b x ↔
      (∃ e : E, (x e = 0 ∨ x e = 1) ∧ v = Pi.single e 1) ∨
      (∃ A ∈ ℱ, dotE E (cutVec E A) x = 1 ∧ v = cutVec E A) ∨
      (active = true ∧ dotE E (starVec E s) x = (b : ℝ) ∧ v = starVec E s) := Iff.rfl

private theorem continuous_dotE {E : Finset (Sym2 V)} (u : E → ℝ) :
    Continuous (fun x : E → ℝ => ∑ e : E, u e * x e) := by
  classical
  suffices ∀ s : Finset E, Continuous (fun x : E → ℝ => ∑ e ∈ s, u e * x e) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    convert ((continuous_const (y := u a)).mul (continuous_apply a)).add ih using 1
    ext x; simp [Finset.sum_insert ha]

private theorem lpFeas_isCompact (ℱ : Set (Finset V)) (E : Finset (Sym2 V)) (s : V)
    (active : Bool) (b : ℕ) :
    IsCompact (LPFeas ℱ E s active b) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : E => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ (fun x hx e _ => hx.1 e)
  have h1 : IsClosed {x : E → ℝ | ∀ e : E, 0 ≤ x e ∧ x e ≤ 1} := by
    have hEq : {x : E → ℝ | ∀ e : E, 0 ≤ x e ∧ x e ≤ 1} =
        ⋂ e : E, ((fun x : E → ℝ => x e) ⁻¹' Set.Icc 0 1) := by
      ext x; simp
    rw [hEq]
    exact isClosed_iInter fun e => isClosed_Icc.preimage (continuous_apply e)
  have h2 : IsClosed {x : E → ℝ | ∀ A ∈ ℱ, 1 ≤ ∑ e : E, cutVec E A e * x e} := by
    have hEq : {x : E → ℝ | ∀ A ∈ ℱ, 1 ≤ ∑ e : E, cutVec E A e * x e} =
        ⋂ A : Finset V, ⋂ (_ : A ∈ ℱ),
          ((fun x : E → ℝ => ∑ e : E, cutVec E A e * x e) ⁻¹' Set.Ici 1) := by
      ext x; simp
    rw [hEq]
    refine isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_Ici.preimage (continuous_dotE (cutVec E A))
  have h3 : IsClosed {x : E → ℝ | active = true → ∑ e : E, starVec E s e * x e ≤ (b : ℝ)} := by
    cases active
    · have hEq : {x : E → ℝ | false = true → ∑ e : E, starVec E s e * x e ≤ (b : ℝ)} =
          Set.univ := by
        ext x; simp
      rw [hEq]; exact isClosed_univ
    · have hEq : {x : E → ℝ | true = true → ∑ e : E, starVec E s e * x e ≤ (b : ℝ)} =
          (fun x : E → ℝ => ∑ e : E, starVec E s e * x e) ⁻¹' Set.Iic (b : ℝ) := by
        ext x; simp
      rw [hEq]
      exact isClosed_Iic.preimage (continuous_dotE (starVec E s))
  exact h1.inter (h2.inter h3)

private theorem lpObj_continuous (c : Sym2 V → ℝ) (E : Finset (Sym2 V)) :
    Continuous (lpObj c E) :=
  continuous_dotE (fun e : E => c e.1)

/-- Every proper subspace `W < ⊤` of `E → ℝ` has a nonzero orthogonal vector `d`. -/
private theorem exists_nonzero_ortho {E : Finset (Sym2 V)} {W : Submodule ℝ (E → ℝ)}
    (hW : W ≠ ⊤) :
    ∃ d : E → ℝ, d ≠ 0 ∧ ∀ w ∈ W, dotE E w d = 0 := by
  classical
  have hv₀ : ∃ v₀ : E → ℝ, v₀ ∉ W := by
    by_contra h
    push Not at h
    exact hW (top_unique fun x _ => h x)
  obtain ⟨v₀, hv₀⟩ := hv₀
  have hq_ne : W.mkQ v₀ ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let _ : Nontrivial ((E → ℝ) ⧸ W) := ⟨⟨W.mkQ v₀, 0, hq_ne⟩⟩
  let b := Module.Basis.ofVectorSpace ℝ ((E → ℝ) ⧸ W)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((E → ℝ) ⧸ W)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton ((E → ℝ) ⧸ W) := b.equivFun.subsingleton
    exact hq_ne (Subsingleton.elim _ _)
  obtain ⟨i₀⟩ := hne
  let φ : (E → ℝ) →ₗ[ℝ] ℝ := (b.coord i₀).comp W.mkQ
  let d : E → ℝ := fun e => φ (Pi.single e 1)
  have hdot : ∀ w : E → ℝ, dotE E w d = φ w := by
    intro w
    have hw : w = ∑ e : E, w e • Pi.single e (1 : ℝ) := by
      ext e'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
  refine ⟨d, ?_, fun w hw => ?_⟩
  · intro hd0
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W (b i₀)
    have h1 : φ v = 1 := by simp [φ, hv]
    have h0 : φ v = 0 := by rw [← hdot v, hd0]; simp [dotE]
    linarith
  · rw [hdot w]
    simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hw]

/-- Stepping by a sufficiently small positive multiple of a direction orthogonal to all tight
constraints preserves LP feasibility. -/
private theorem exists_small_feasible_step [Finite V] [DecidableEq V]
    {ℱ : Set (Finset V)} {E : Finset (Sym2 V)} {s : V} {active : Bool} {b : ℕ}
    {x d' : E → ℝ} (hx : x ∈ LPFeas ℱ E s active b)
    (hd' : ∀ v ∈ tightVecs ℱ E s active b x, dotE E v d' = 0) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • d' ∈ LPFeas ℱ E s active b := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let slacks : Finset ℝ :=
    (Finset.univ.filter (fun e : E => 0 < x e)).image (fun e => x e / (|d' e| + 1)) ∪
    (Finset.univ.filter (fun e : E => x e < 1)).image (fun e => (1 - x e) / (|d' e| + 1)) ∪
    ((Finset.univ : Finset (Finset V)).filter
      (fun A => A ∈ ℱ ∧ 1 < dotE E (cutVec E A) x)).image
        (fun A => (dotE E (cutVec E A) x - 1) / (|dotE E (cutVec E A) d'| + 1)) ∪
    (if active = true ∧ dotE E (starVec E s) x < (b : ℝ) then
      {((b : ℝ) - dotE E (starVec E s) x) / (|dotE E (starVec E s) d'| + 1)} else ∅) ∪
    {1}
  have hslacks_ne : slacks.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  have hslacks_pos : ∀ r ∈ slacks, 0 < r := by
    intro r hr
    simp only [slacks, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hr
    rcases hr with (((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨A, hA, rfl⟩) | hstar) | rfl
    · exact div_pos he (by linarith [abs_nonneg (d' e)])
    · exact div_pos (sub_pos.mpr he) (by linarith [abs_nonneg (d' e)])
    · exact div_pos (sub_pos.mpr hA.2) (by linarith [abs_nonneg (dotE E (cutVec E A) d')])
    · split_ifs at hstar with hcond
      · rw [Finset.mem_singleton] at hstar; subst hstar
        exact div_pos (sub_pos.mpr hcond.2) (by linarith [abs_nonneg (dotE E (starVec E s) d')])
      · simp at hstar
    · norm_num
  obtain ⟨ε, hε_mem, hε_min⟩ := Finset.exists_min_image slacks id hslacks_ne
  have hε_pos : 0 < ε := hslacks_pos ε hε_mem
  refine ⟨ε, hε_pos, ?_, ?_, ?_⟩
  · intro e
    have h01 := hx.1 e
    constructor
    · by_cases h0 : x e = 0
      · have hde : d' e = 0 := by
          have := hd' (Pi.single e 1) (Or.inl ⟨e, Or.inl h0, rfl⟩)
          simpa [dotE, Pi.single_apply] using this
        simp [h0, hde]
      · have hpos : 0 < x e := lt_of_le_of_ne h01.1 (Ne.symm h0)
        have hε_le : ε ≤ x e / (|d' e| + 1) := hε_min _ (by
          simp only [slacks, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨e, hpos, rfl⟩))))
        have hden : 0 < |d' e| + 1 := by linarith [abs_nonneg (d' e)]
        have h1 : ε * (|d' e| + 1) ≤ x e := (le_div_iff₀ hden).mp hε_le
        have h2 : -|d' e| ≤ d' e := neg_abs_le (d' e)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
    · by_cases h1 : x e = 1
      · have hde : d' e = 0 := by
          have := hd' (Pi.single e 1) (Or.inl ⟨e, Or.inr h1, rfl⟩)
          simpa [dotE, Pi.single_apply] using this
        simp [h1, hde]
      · have hlt : x e < 1 := lt_of_le_of_ne h01.2 h1
        have hε_le : ε ≤ (1 - x e) / (|d' e| + 1) := hε_min _ (by
          simp only [slacks, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, hlt, rfl⟩))))
        have hden : 0 < |d' e| + 1 := by linarith [abs_nonneg (d' e)]
        have h2 : ε * (|d' e| + 1) ≤ 1 - x e := (le_div_iff₀ hden).mp hε_le
        have h3 : d' e ≤ |d' e| := le_abs_self (d' e)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
  · intro A hA
    have hge : 1 ≤ dotE E (cutVec E A) x := hx.2.1 A hA
    have hdot_add : ∑ e : E, cutVec E A e * (x + ε • d') e =
        dotE E (cutVec E A) x + ε * dotE E (cutVec E A) d' := by
      simp only [dotE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hdot_add]
    by_cases heq : dotE E (cutVec E A) x = 1
    · have h0 := hd' (cutVec E A) (Or.inr (Or.inl ⟨A, hA, heq, rfl⟩))
      rw [heq, h0]; linarith
    · have hgt : 1 < dotE E (cutVec E A) x := lt_of_le_of_ne hge (Ne.symm heq)
      have hε_le : ε ≤ (dotE E (cutVec E A) x - 1) / (|dotE E (cutVec E A) d'| + 1) :=
        hε_min _ (by
          simp only [slacks, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inr ⟨A, ⟨hA, hgt⟩, rfl⟩)))
      have hden : 0 < |dotE E (cutVec E A) d'| + 1 := by
        linarith [abs_nonneg (dotE E (cutVec E A) d')]
      have h1 : ε * (|dotE E (cutVec E A) d'| + 1) ≤ dotE E (cutVec E A) x - 1 :=
        (le_div_iff₀ hden).mp hε_le
      have h2 : -|dotE E (cutVec E A) d'| ≤ dotE E (cutVec E A) d' := neg_abs_le _
      nlinarith
  · intro hact
    have hle : dotE E (starVec E s) x ≤ (b : ℝ) := hx.2.2 hact
    have hdot_add : ∑ e : E, starVec E s e * (x + ε • d') e =
        dotE E (starVec E s) x + ε * dotE E (starVec E s) d' := by
      simp only [dotE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hdot_add]
    by_cases heq : dotE E (starVec E s) x = (b : ℝ)
    · have h0 := hd' (starVec E s) (Or.inr (Or.inr ⟨hact, heq, rfl⟩))
      rw [heq, h0]; linarith
    · have hlt : dotE E (starVec E s) x < (b : ℝ) := lt_of_le_of_ne hle heq
      have hε_le : ε ≤ ((b : ℝ) - dotE E (starVec E s) x) / (|dotE E (starVec E s) d'| + 1) :=
        hε_min _ (by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hcond : active = true ∧ dotE E (starVec E s) x < (b : ℝ) := ⟨hact, hlt⟩
          split_ifs
          exact Finset.mem_singleton_self _)
      have hden : 0 < |dotE E (starVec E s) d'| + 1 := by
        linarith [abs_nonneg (dotE E (starVec E s) d')]
      have h1 : ε * (|dotE E (starVec E s) d'| + 1) ≤ (b : ℝ) - dotE E (starVec E s) x :=
        (le_div_iff₀ hden).mp hε_le
      have h2 : dotE E (starVec E s) d' ≤ |dotE E (starVec E s) d'| := le_abs_self _
      nlinarith

/-- **Extreme-point rank theorem**: if `LPFeas ℱ E s active b` is nonempty, there exists an
LP-optimal `x* ∈ LPFeas ℱ E s active b` whose tight constraint vectors span all of `E → ℝ`. -/
theorem exists_basic_optimal [Finite V] [DecidableEq V] (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (E : Finset (Sym2 V)) (s : V) (active : Bool) (b : ℕ)
    (hne : (LPFeas ℱ E s active b).Nonempty) :
    ∃ x ∈ LPFeas ℱ E s active b,
      (∀ y ∈ LPFeas ℱ E s active b, lpObj c E x ≤ lpObj c E y) ∧
      Submodule.span ℝ (tightVecs ℱ E s active b x) = ⊤ := by
  classical
  have hcomp := lpFeas_isCompact ℱ E s active b
  obtain ⟨x₀, hx₀_feas, hx₀_min⟩ :=
    hcomp.exists_isMinOn hne (lpObj_continuous c E).continuousOn
  let opt : ℝ := lpObj c E x₀
  let Pstar : Set (E → ℝ) := {x ∈ LPFeas ℱ E s active b | lpObj c E x = opt}
  let dims : Finset ℕ := (Finset.range (Fintype.card E + 1)).filter
    (fun k => ∃ x ∈ Pstar, Module.finrank ℝ (Submodule.span ℝ (tightVecs ℱ E s active b x)) = k)
  have hdims_ne : dims.Nonempty := by
    let k₀ := Module.finrank ℝ (Submodule.span ℝ (tightVecs ℱ E s active b x₀))
    have hk₀_le : k₀ ≤ Fintype.card E := by
      have h1 := Submodule.finrank_le (Submodule.span ℝ (tightVecs ℱ E s active b x₀))
      simpa [Module.finrank_pi] using h1
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x₀, ⟨hx₀_feas, rfl⟩, rfl⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := Finset.exists_max_image dims id hdims_ne
  obtain ⟨x, hxP, hx_dim⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hx_opt : ∀ y ∈ LPFeas ℱ E s active b, lpObj c E x ≤ lpObj c E y := by
    intro y hy
    rw [hxP.2]
    exact hx₀_min hy
  refine ⟨x, hxP.1, hx_opt, ?_⟩
  by_contra hspan_ne
  obtain ⟨d, hd_ne, hd_ortho⟩ := exists_nonzero_ortho hspan_ne
  have htight_zero : ∀ v ∈ tightVecs ℱ E s active b x, dotE E v d = 0 :=
    fun v hv => hd_ortho v (Submodule.subset_span hv)
  have hobj_d : lpObj c E d = 0 := by
    have hadd : ∀ t : ℝ, lpObj c E (x + t • d) = lpObj c E x + t * lpObj c E d := by
      intro t
      simp only [lpObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    obtain ⟨ε₁, hε₁_pos, hε₁_feas⟩ := exists_small_feasible_step hxP.1 htight_zero
    have hge0 : 0 ≤ lpObj c E d := by
      have h1 := hx_opt (x + ε₁ • d) hε₁_feas
      rw [hadd ε₁] at h1; nlinarith
    have hneg_zero : ∀ v ∈ tightVecs ℱ E s active b x, dotE E v (-d) = 0 := by
      intro v hv
      have hEq : dotE E v (-d) = -dotE E v d := by simp [dotE, Finset.sum_neg_distrib]
      rw [hEq, htight_zero v hv, neg_zero]
    obtain ⟨ε₂, hε₂_pos, hε₂_feas⟩ := exists_small_feasible_step hxP.1 hneg_zero
    have hle0 : lpObj c E d ≤ 0 := by
      have h1 := hx_opt (x + ε₂ • (-d)) hε₂_feas
      have hEq : x + ε₂ • (-d) = x + (-ε₂) • d := by ext e; simp
      rw [hEq, hadd (-ε₂)] at h1; nlinarith
    linarith
  have hex_coord : ∃ e₀ : E, d e₀ ≠ 0 := by
    by_contra h; push Not at h; exact hd_ne (funext h)
  obtain ⟨e₀, he₀⟩ := hex_coord
  let d₁ : E → ℝ := if 0 < d e₀ then d else -d
  have hd₁_pos : 0 < d₁ e₀ := by
    dsimp only [d₁]
    split_ifs with h
    · exact h
    · push Not at h; simp [lt_of_le_of_ne h he₀]
  have hd₁_ortho : ∀ v ∈ Submodule.span ℝ (tightVecs ℱ E s active b x), dotE E v d₁ = 0 := by
    intro v hv
    dsimp only [d₁]
    split_ifs
    · exact hd_ortho v hv
    · have hEq : dotE E v (-d) = -dotE E v d := by simp [dotE, Finset.sum_neg_distrib]
      rw [hEq, hd_ortho v hv, neg_zero]
  have hobj_d₁ : lpObj c E d₁ = 0 := by
    dsimp only [d₁]
    split_ifs
    · exact hobj_d
    · have hEq : lpObj c E (-d) = -lpObj c E d := by simp [lpObj, Finset.sum_neg_distrib]
      rw [hEq, hobj_d, neg_zero]
  let raySet : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • d₁ ∈ LPFeas ℱ E s active b}
  have hray_sub : raySet ⊆ Set.Icc 0 (1 / d₁ e₀) := by
    intro t ⟨ht0, ht_feas⟩
    refine ⟨ht0, ?_⟩
    have hle1 : (x + t • d₁) e₀ ≤ 1 := (ht_feas.1 e₀).2
    have hx0 : 0 ≤ x e₀ := (hxP.1.1 e₀).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle1
    rw [le_div_iff₀ hd₁_pos]; linarith
  have hray_closed : IsClosed raySet :=
    isClosed_Ici.inter (hcomp.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hray_comp : IsCompact raySet := isCompact_Icc.of_isClosed_subset hray_closed hray_sub
  have hray_ne : raySet.Nonempty := ⟨0, le_rfl, by simpa using hxP.1⟩
  obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
    hray_comp.exists_isMaxOn hray_ne continuousOn_id
  let y : E → ℝ := x + tmax • d₁
  have hy_feas : y ∈ LPFeas ℱ E s active b := htmax_mem.2
  have hy_opt : lpObj c E y = opt := by
    have hadd : lpObj c E y = lpObj c E x + tmax * lpObj c E d₁ := by
      simp only [y, lpObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hadd, hobj_d₁, mul_zero, add_zero, hxP.2]
  have hyP : y ∈ Pstar := ⟨hy_feas, hy_opt⟩
  have htight_sub : tightVecs ℱ E s active b x ⊆ tightVecs ℱ E s active b y := by
    intro v hv
    have hdot_y : dotE E v y = dotE E v x := by
      have hadd : dotE E v y = dotE E v x + tmax * dotE E v d₁ := by
        simp only [y, dotE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hadd, hd₁_ortho v (Submodule.subset_span hv), mul_zero, add_zero]
    rcases hv with ⟨e, he, rfl⟩ | ⟨A, hA, hEq, rfl⟩ | ⟨hact, hEq, rfl⟩
    · have hye : y e = x e := by simpa [dotE, Pi.single_apply] using hdot_y
      exact Or.inl ⟨e, by rwa [hye], rfl⟩
    · exact Or.inr (Or.inl ⟨A, hA, by rwa [hdot_y], rfl⟩)
    · exact Or.inr (Or.inr ⟨hact, by rwa [hdot_y], rfl⟩)
  have hnew_tight : ∃ v ∈ tightVecs ℱ E s active b y,
      v ∉ Submodule.span ℝ (tightVecs ℱ E s active b x) := by
    by_contra hno
    push Not at hno
    obtain ⟨ε, hε_pos, hstep_feas⟩ :=
      exists_small_feasible_step hy_feas (fun v hv => hd₁_ortho v (hno v hv))
    have hEq : x + (tmax + ε) • d₁ = y + ε • d₁ := by ext e; simp [y]; ring
    have hmem : tmax + ε ∈ raySet := ⟨by linarith [htmax_mem.1], hEq ▸ hstep_feas⟩
    have hle : tmax + ε ≤ tmax := htmax_max hmem
    linarith
  obtain ⟨v, hv_y, hv_not_span⟩ := hnew_tight
  have hlt_span : Submodule.span ℝ (tightVecs ℱ E s active b x) <
      Submodule.span ℝ (tightVecs ℱ E s active b y) :=
    lt_of_le_of_ne (Submodule.span_mono htight_sub) fun hEq =>
      hv_not_span (hEq ▸ Submodule.subset_span hv_y)
  have hlt_dim : Module.finrank ℝ (Submodule.span ℝ (tightVecs ℱ E s active b x)) <
      Module.finrank ℝ (Submodule.span ℝ (tightVecs ℱ E s active b y)) :=
    Submodule.finrank_lt_finrank_of_lt hlt_span
  let ky := Module.finrank ℝ (Submodule.span ℝ (tightVecs ℱ E s active b y))
  have hky_le : ky ≤ Fintype.card E := by
    have h1 := Submodule.finrank_le (Submodule.span ℝ (tightVecs ℱ E s active b y))
    simpa [Module.finrank_pi] using h1
  have hky_mem : ky ∈ dims :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), y, hyP, rfl⟩
  have hle_max : ky ≤ kmax := hkmax_max ky hky_mem
  omega

end DegreeBoundedLP

section LaminarUncrossing

variable {V : Type*}

/-- Two sets `A, B` cross if none of `A ⊆ B`, `B ⊆ A`, `Disjoint A B` holds. -/
def Crosses (A B : Finset V) : Prop :=
  ¬ A ⊆ B ∧ ¬ B ⊆ A ∧ ¬ Disjoint A B

/-- A family `ℒ` is laminar if no two members cross. -/
def IsLaminar (ℒ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℒ, ∀ B ∈ ℒ, ¬ Crosses A B

theorem crosses_iff {A B : Finset V} :
    Crosses A B ↔ ¬ A ⊆ B ∧ ¬ B ⊆ A ∧ ¬ Disjoint A B := Iff.rfl

theorem isLaminar_iff {ℒ : Finset (Finset V)} :
    IsLaminar ℒ ↔ ∀ A ∈ ℒ, ∀ B ∈ ℒ, ¬ Crosses A B := Iff.rfl

variable [DecidableEq V]

private theorem cutVec_submod (E : Finset (Sym2 V)) (A B : Finset V) (e : E) :
    cutVec E (A ∩ B) e + cutVec E (A ∪ B) e ≤ cutVec E A e + cutVec E B e := by
  classical
  simp only [cutVec]
  obtain ⟨a, b, he⟩ : ∃ a b : V, e.1 = s(a, b) := ⟨e.1.out.1, e.1.out.2, e.1.out_eq.symm⟩
  rw [he]
  simp only [edgeCoversSet_mk_iff, Finset.mem_inter, Finset.mem_union]
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;>
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;>
    simp [haA, hbA, haB, hbB]

private theorem cutVec_posimod (E : Finset (Sym2 V)) (A B : Finset V) (e : E) :
    cutVec E (A \ B) e + cutVec E (B \ A) e ≤ cutVec E A e + cutVec E B e := by
  classical
  simp only [cutVec]
  obtain ⟨a, b, he⟩ : ∃ a b : V, e.1 = s(a, b) := ⟨e.1.out.1, e.1.out.2, e.1.out_eq.symm⟩
  rw [he]
  simp only [edgeCoversSet_mk_iff, Finset.mem_sdiff]
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;>
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;>
    simp [haA, hbA, haB, hbB]

private theorem crosses_of_crosses_inter {A B C : Finset V} (hAB : Crosses A B)
    (hCB : ¬ Crosses C B) (hC : Crosses C (A ∩ B)) : Crosses C A := by
  have h1 : (C ∩ (A ∩ B)).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hC.2.2
  have hCA_ne : ¬ Disjoint C A :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (h1.mono (Finset.inter_subset_inter_left
      Finset.inter_subset_left))
  have hCB_ne : ¬ Disjoint C B :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (h1.mono (Finset.inter_subset_inter_left
      Finset.inter_subset_right))
  have hBC_not : ¬ B ⊆ C := fun h => hC.2.1 (Finset.inter_subset_right.trans h)
  have hCB_sub : C ⊆ B := by
    by_contra h
    exact hCB ⟨h, hBC_not, hCB_ne⟩
  refine ⟨?_, ?_, hCA_ne⟩
  · intro hCA; exact hC.1 (Finset.subset_inter hCA hCB_sub)
  · intro hAC; exact hAB.1 (hAC.trans hCB_sub)

private theorem crosses_of_crosses_union {A B C : Finset V} (hAB : Crosses A B)
    (hCB : ¬ Crosses C B) (hC : Crosses C (A ∪ B)) : Crosses C A := by
  have hCB_not : ¬ C ⊆ B := fun h => hC.1 (h.trans Finset.subset_union_right)
  by_cases hBC : B ⊆ C
  · have hAB_ne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hAB.2.2
    have hCA_ne : ¬ Disjoint C A := by
      rw [Finset.not_disjoint_iff]
      obtain ⟨x, hx⟩ := hAB_ne
      rw [Finset.mem_inter] at hx
      exact ⟨x, hBC hx.2, hx.1⟩
    refine ⟨?_, ?_, hCA_ne⟩
    · intro hCA; exact hC.1 (hCA.trans Finset.subset_union_left)
    · intro hAC; exact hC.2.1 (Finset.union_subset hAC hBC)
  · have hdisj : Disjoint C B := by
      by_contra hnd; exact hCB ⟨hCB_not, hBC, hnd⟩
    have hCA_ne : ¬ Disjoint C A := by
      intro hd; exact hC.2.2 (Finset.disjoint_union_right.mpr ⟨hd, hdisj⟩)
    refine ⟨?_, ?_, hCA_ne⟩
    · intro hCA; exact hC.1 (hCA.trans Finset.subset_union_left)
    · intro hAC
      obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hAB.2.2
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdisj (hAC hx.1) hx.2

private theorem crosses_of_crosses_sdiff_left {A B C : Finset V} (hAB : Crosses A B)
    (hCB : ¬ Crosses C B) (hC : Crosses C (A \ B)) : Crosses C A := by
  have h1 : (C ∩ (A \ B)).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hC.2.2
  have hCA_ne : ¬ Disjoint C A :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (h1.mono (Finset.inter_subset_inter_left
      Finset.sdiff_subset))
  have hCB_not : ¬ C ⊆ B := by
    intro h
    obtain ⟨x, hx⟩ := h1
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx
    exact hx.2.2 (h hx.1)
  by_cases hBC : B ⊆ C
  · refine ⟨?_, ?_, hCA_ne⟩
    · intro hCA
      exact hAB.2.1 (hBC.trans hCA)
    · intro hAC; exact hC.2.1 (Finset.sdiff_subset.trans hAC)
  · have hdisj : Disjoint C B := by
      by_contra hnd; exact hCB ⟨hCB_not, hBC, hnd⟩
    refine ⟨?_, ?_, hCA_ne⟩
    · intro hCA
      exact hC.1 (fun y hy => Finset.mem_sdiff.mpr ⟨hCA hy, Finset.disjoint_left.mp hdisj hy⟩)
    · intro hAC; exact hC.2.1 (Finset.sdiff_subset.trans hAC)

private theorem crosses_of_crosses_sdiff_right {A B C : Finset V} (hAB : Crosses A B)
    (hCB : ¬ Crosses C B) (hC : Crosses C (B \ A)) : Crosses C A := by
  have h1 : (C ∩ (B \ A)).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hC.2.2
  have hCB_ne : ¬ Disjoint C B :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (h1.mono (Finset.inter_subset_inter_left
      Finset.sdiff_subset))
  have hBC_not : ¬ B ⊆ C := fun h => hC.2.1 (Finset.sdiff_subset.trans h)
  have hCB_sub : C ⊆ B := by
    by_contra h; exact hCB ⟨h, hBC_not, hCB_ne⟩
  have hCA_ne : ¬ Disjoint C A := by
    intro hd
    exact hC.1 (fun y hy => Finset.mem_sdiff.mpr ⟨hCB_sub hy, Finset.disjoint_left.mp hd hy⟩)
  refine ⟨?_, ?_, hCA_ne⟩
  · intro hCA
    obtain ⟨x, hx⟩ := h1
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx
    exact hx.2.2 (hCA hx.1)
  · intro hAC; exact hAB.1 (hAC.trans hCB_sub)

variable [Fintype V]

private theorem cutVec_compl (E : Finset (Sym2 V)) (A : Finset V) :
    cutVec E Aᶜ = cutVec E A := by
  classical
  ext e
  simp only [cutVec]
  congr 1
  exact propext edgeCoversSet_compl_iff

/-- **Uncrossing tight cuts**: for a symmetric uncrossable family `ℱ` and a strictly positive
LP-feasible vector `x`, there is a linearly independent laminar family `ℒ` of tight cuts avoiding
`s` whose cut vectors span all tight cuts of `x`. -/
theorem exists_laminar_tight_basis {ℱ : Set (Finset V)} (hunc : IsUncrossable ℱ)
    (hsym : IsSymmetric ℱ) {E : Finset (Sym2 V)} {s : V} {active : Bool} {b : ℕ}
    {x : E → ℝ} (hx : x ∈ LPFeas ℱ E s active b) (hx_pos : ∀ e : E, 0 < x e) :
    ∃ ℒ : Finset (Finset V),
      IsLaminar ℒ ∧
      (∀ A ∈ ℒ, A ∈ ℱ ∧ s ∉ A ∧ dotE E (cutVec E A) x = 1) ∧
      LinearIndependent ℝ (fun A : ℒ => cutVec E A.1) ∧
      ∀ A ∈ ℱ, dotE E (cutVec E A) x = 1 →
        cutVec E A ∈ Submodule.span ℝ (Set.range (fun B : ℒ => cutVec E B.1)) := by
  classical
  let 𝒯s : Finset (Finset V) :=
    Finset.univ.filter (fun A => A ∈ ℱ ∧ s ∉ A ∧ dotE E (cutVec E A) x = 1)
  let validLams : Finset (Finset (Finset V)) :=
    𝒯s.powerset.filter (fun ℒ => IsLaminar ℒ ∧ LinearIndependent ℝ (fun A : ℒ => cutVec E A.1))
  have hne : validLams.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_, ?_⟩⟩
    · intro A hA; simp at hA
    · exact linearIndependent_empty_type
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := Finset.exists_max_image validLams Finset.card hne
  obtain ⟨hℒ_sub, hℒ_lam, hℒ_li⟩ := Finset.mem_filter.mp hℒ_mem
  have hℒ_props : ∀ A ∈ ℒ, A ∈ ℱ ∧ s ∉ A ∧ dotE E (cutVec E A) x = 1 := fun A hA =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hℒ_sub hA)).2
  let spanℒ : Submodule ℝ (E → ℝ) := Submodule.span ℝ (Set.range (fun B : ℒ => cutVec E B.1))
  refine ⟨ℒ, hℒ_lam, hℒ_props, hℒ_li, ?_⟩
  suffices hspan : ∀ A ∈ 𝒯s, cutVec E A ∈ spanℒ by
    intro A hAF hAtight
    by_cases hsA : s ∉ A
    · exact hspan A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAF, hsA, hAtight⟩)
    · push Not at hsA
      have hcF : Aᶜ ∈ ℱ := (isSymmetric_iff.mp hsym) hAF
      have hcS : s ∉ Aᶜ := by simp [hsA]
      have hcTight : dotE E (cutVec E Aᶜ) x = 1 := by rw [cutVec_compl]; exact hAtight
      rw [← cutVec_compl E A]
      exact hspan Aᶜ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcF, hcS, hcTight⟩)
  by_contra hnot
  push Not at hnot
  let bad : Finset (Finset V) := 𝒯s.filter (fun A => cutVec E A ∉ spanℒ)
  have hbad_ne : bad.Nonempty := by
    obtain ⟨A, hA1, hA2⟩ := hnot
    exact ⟨A, Finset.mem_filter.mpr ⟨hA1, hA2⟩⟩
  let crossCount (A : Finset V) : ℕ := (ℒ.filter (fun B => Crosses A B)).card
  obtain ⟨A, hA_bad, hA_min⟩ := Finset.exists_min_image bad crossCount hbad_ne
  obtain ⟨hA_𝒯s, hA_notspan⟩ := Finset.mem_filter.mp hA_bad
  obtain ⟨hAF, hsA, hAtight⟩ := (Finset.mem_filter.mp hA_𝒯s).2
  by_cases hcr0 : crossCount A = 0
  · have hA_notℒ : A ∉ ℒ := fun h => hA_notspan (Submodule.subset_span ⟨⟨A, h⟩, rfl⟩)
    have hno_cross : ∀ B ∈ ℒ, ¬ Crosses A B := by
      intro B hB hcr
      have hpos : 0 < crossCount A := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hcr⟩⟩
      omega
    have hlam' : IsLaminar (insert A ℒ) := by
      intro X hX Y hY
      rw [Finset.mem_insert] at hX hY
      rcases hX with rfl | hX' <;> rcases hY with rfl | hY'
      · intro h; exact h.1 Finset.Subset.rfl
      · exact hno_cross Y hY'
      · intro h; exact hno_cross X hX' ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩
      · exact hℒ_lam X hX' Y hY'
    have hli' : LinearIndependent ℝ (fun X : (insert A ℒ : Finset (Finset V)) => cutVec E X.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g ⟨A, Finset.mem_insert_self A ℒ⟩ • cutVec E A +
          ∑ B : ℒ, g ⟨B.1, Finset.mem_insert_of_mem B.2⟩ • cutVec E B.1 = 0 := by
        let e : Option ℒ ≃ (insert A ℒ : Finset (Finset V)) :=
          { toFun := fun o => match o with
              | none => ⟨A, Finset.mem_insert_self A ℒ⟩
              | some B => ⟨B.1, Finset.mem_insert_of_mem B.2⟩
            invFun := fun X => if h : X.1 = A then none
              else some ⟨X.1, (Finset.mem_insert.mp X.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some B =>
                have hne : B.1 ≠ A := fun h => hA_notℒ (h ▸ B.2)
                simp [hne]
            right_inv := fun X => by
              by_cases h : X.1 = A
              · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
              · simp [h] }
        have hEq : ∑ X : (insert A ℒ : Finset (Finset V)), g X • cutVec E X.1 =
            g ⟨A, Finset.mem_insert_self A ℒ⟩ • cutVec E A +
              ∑ B : ℒ, g ⟨B.1, Finset.mem_insert_of_mem B.2⟩ • cutVec E B.1 := by
          rw [← Equiv.sum_comp e]; simp [Fintype.sum_option, e]
        rw [← hEq]; exact hg
      have hgA : g ⟨A, Finset.mem_insert_self A ℒ⟩ = 0 := by
        by_contra hne
        have hmem : cutVec E A ∈ spanℒ := by
          have hEq : cutVec E A =
              (-(g ⟨A, Finset.mem_insert_self A ℒ⟩)⁻¹) •
                ∑ B : ℒ, g ⟨B.1, Finset.mem_insert_of_mem B.2⟩ • cutVec E B.1 := by
            have h1 : g ⟨A, Finset.mem_insert_self A ℒ⟩ • cutVec E A =
                -(∑ B : ℒ, g ⟨B.1, Finset.mem_insert_of_mem B.2⟩ • cutVec E B.1) :=
              eq_neg_of_add_eq_zero_left hsum
            rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [hEq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun B _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, rfl⟩))
        exact hA_notspan hmem
      rw [hgA, zero_smul, zero_add] at hsum
      have hgB := (Fintype.linearIndependent_iff.mp hℒ_li)
        (fun B : ℒ => g ⟨B.1, Finset.mem_insert_of_mem B.2⟩) hsum
      intro X
      by_cases hXA : X.1 = A
      · have hEq : X = ⟨A, Finset.mem_insert_self A ℒ⟩ := Subtype.ext hXA
        rw [hEq]; exact hgA
      · have hXℒ : X.1 ∈ ℒ := (Finset.mem_insert.mp X.2).resolve_left hXA
        have hEq : X = ⟨X.1, Finset.mem_insert_of_mem hXℒ⟩ := Subtype.ext rfl
        rw [hEq]; exact hgB ⟨X.1, hXℒ⟩
    have hins_mem : insert A ℒ ∈ validLams :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hA_𝒯s, Finset.mem_powerset.mp hℒ_sub⟩), hlam', hli'⟩
    have hle := hℒ_max (insert A ℒ) hins_mem
    rw [Finset.card_insert_of_notMem hA_notℒ] at hle
    omega
  · obtain ⟨B, hB_filt⟩ := Finset.card_pos.mp (by omega : 0 < crossCount A)
    obtain ⟨hB_ℒ, hAB_cross⟩ := Finset.mem_filter.mp hB_filt
    obtain ⟨hBF, hsB, hBtight⟩ := hℒ_props B hB_ℒ
    have hB_span : cutVec E B ∈ spanℒ := Submodule.subset_span ⟨⟨B, hB_ℒ⟩, rfl⟩
    rcases (isUncrossable_iff.mp hunc) hAF hBF with ⟨hInterF, hUnionF⟩ | ⟨hDiff1F, hDiff2F⟩
    · have h1 : 1 ≤ dotE E (cutVec E (A ∩ B)) x := hx.2.1 (A ∩ B) hInterF
      have h2 : 1 ≤ dotE E (cutVec E (A ∪ B)) x := hx.2.1 (A ∪ B) hUnionF
      have hsum_le : dotE E (cutVec E (A ∩ B)) x + dotE E (cutVec E (A ∪ B)) x ≤
          dotE E (cutVec E A) x + dotE E (cutVec E B) x := by
        simp only [dotE, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        have hle := cutVec_submod E A B e
        nlinarith [hx_pos e]
      have hInter_t : dotE E (cutVec E (A ∩ B)) x = 1 := by linarith
      have hUnion_t : dotE E (cutVec E (A ∪ B)) x = 1 := by linarith
      have hvec_eq : cutVec E (A ∩ B) + cutVec E (A ∪ B) = cutVec E A + cutVec E B := by
        have hsum0 : ∑ e : E, ((cutVec E A e + cutVec E B e) -
            (cutVec E (A ∩ B) e + cutVec E (A ∪ B) e)) * x e = 0 := by
          have hEq : ∑ e : E, ((cutVec E A e + cutVec E B e) -
              (cutVec E (A ∩ B) e + cutVec E (A ∪ B) e)) * x e =
              (dotE E (cutVec E A) x + dotE E (cutVec E B) x) -
              (dotE E (cutVec E (A ∩ B)) x + dotE E (cutVec E (A ∪ B)) x) := by
            simp only [dotE, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => by ring
          rw [hEq, hAtight, hBtight, hInter_t, hUnion_t]; ring
        have hterm0 : ∀ e ∈ (Finset.univ : Finset E),
            ((cutVec E A e + cutVec E B e) -
              (cutVec E (A ∩ B) e + cutVec E (A ∪ B) e)) * x e = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
            mul_nonneg (sub_nonneg.mpr (cutVec_submod E A B e)) (le_of_lt (hx_pos e))).mp hsum0
        ext e
        have he0 := hterm0 e (Finset.mem_univ e)
        have hsub0 : (cutVec E A e + cutVec E B e) -
            (cutVec E (A ∩ B) e + cutVec E (A ∪ B) e) = 0 :=
          (mul_eq_zero.mp he0).resolve_right (ne_of_gt (hx_pos e))
        simp only [Pi.add_apply]; linarith
      have hInter_𝒯s : A ∩ B ∈ 𝒯s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInterF,
          fun h => hsA (Finset.mem_inter.mp h).1, hInter_t⟩
      have hUnion_𝒯s : A ∪ B ∈ 𝒯s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUnionF,
          fun h => (Finset.mem_union.mp h).elim hsA hsB, hUnion_t⟩
      have hcr_lt_inter : crossCount (A ∩ B) < crossCount A := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro C hC
          obtain ⟨hCℒ, hCcr⟩ := Finset.mem_filter.mp hC
          refine Finset.mem_filter.mpr ⟨hCℒ, ?_⟩
          have hCcr' : Crosses C (A ∩ B) := ⟨hCcr.2.1, hCcr.1, fun hd => hCcr.2.2 hd.symm⟩
          have hCA := crosses_of_crosses_inter hAB_cross (hℒ_lam C hCℒ B hB_ℒ) hCcr'
          exact ⟨hCA.2.1, hCA.1, fun hd => hCA.2.2 hd.symm⟩
        · intro hEq
          have hB_in : B ∈ ℒ.filter (fun C => Crosses A C) :=
            Finset.mem_filter.mpr ⟨hB_ℒ, hAB_cross⟩
          rw [← hEq, Finset.mem_filter] at hB_in
          exact hB_in.2.1 Finset.inter_subset_right
      have hcr_lt_union : crossCount (A ∪ B) < crossCount A := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro C hC
          obtain ⟨hCℒ, hCcr⟩ := Finset.mem_filter.mp hC
          refine Finset.mem_filter.mpr ⟨hCℒ, ?_⟩
          have hCcr' : Crosses C (A ∪ B) := ⟨hCcr.2.1, hCcr.1, fun hd => hCcr.2.2 hd.symm⟩
          have hCA := crosses_of_crosses_union hAB_cross (hℒ_lam C hCℒ B hB_ℒ) hCcr'
          exact ⟨hCA.2.1, hCA.1, fun hd => hCA.2.2 hd.symm⟩
        · intro hEq
          have hB_in : B ∈ ℒ.filter (fun C => Crosses A C) :=
            Finset.mem_filter.mpr ⟨hB_ℒ, hAB_cross⟩
          rw [← hEq, Finset.mem_filter] at hB_in
          exact hB_in.2.2.1 Finset.subset_union_right
      have hInter_span : cutVec E (A ∩ B) ∈ spanℒ := by
        by_contra h
        have hle := hA_min (A ∩ B) (Finset.mem_filter.mpr ⟨hInter_𝒯s, h⟩)
        omega
      have hUnion_span : cutVec E (A ∪ B) ∈ spanℒ := by
        by_contra h
        have hle := hA_min (A ∪ B) (Finset.mem_filter.mpr ⟨hUnion_𝒯s, h⟩)
        omega
      have hA_eq : cutVec E A = cutVec E (A ∩ B) + cutVec E (A ∪ B) - cutVec E B := by
        rw [hvec_eq]; abel
      exact hA_notspan (hA_eq ▸ Submodule.sub_mem _ (Submodule.add_mem _ hInter_span hUnion_span)
        hB_span)
    · have h1 : 1 ≤ dotE E (cutVec E (A \ B)) x := hx.2.1 (A \ B) hDiff1F
      have h2 : 1 ≤ dotE E (cutVec E (B \ A)) x := hx.2.1 (B \ A) hDiff2F
      have hsum_le : dotE E (cutVec E (A \ B)) x + dotE E (cutVec E (B \ A)) x ≤
          dotE E (cutVec E A) x + dotE E (cutVec E B) x := by
        simp only [dotE, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        have hle := cutVec_posimod E A B e
        nlinarith [hx_pos e]
      have hD1_t : dotE E (cutVec E (A \ B)) x = 1 := by linarith
      have hD2_t : dotE E (cutVec E (B \ A)) x = 1 := by linarith
      have hvec_eq : cutVec E (A \ B) + cutVec E (B \ A) = cutVec E A + cutVec E B := by
        have hsum0 : ∑ e : E, ((cutVec E A e + cutVec E B e) -
            (cutVec E (A \ B) e + cutVec E (B \ A) e)) * x e = 0 := by
          have hEq : ∑ e : E, ((cutVec E A e + cutVec E B e) -
              (cutVec E (A \ B) e + cutVec E (B \ A) e)) * x e =
              (dotE E (cutVec E A) x + dotE E (cutVec E B) x) -
              (dotE E (cutVec E (A \ B)) x + dotE E (cutVec E (B \ A)) x) := by
            simp only [dotE, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => by ring
          rw [hEq, hAtight, hBtight, hD1_t, hD2_t]; ring
        have hterm0 : ∀ e ∈ (Finset.univ : Finset E),
            ((cutVec E A e + cutVec E B e) -
              (cutVec E (A \ B) e + cutVec E (B \ A) e)) * x e = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
            mul_nonneg (sub_nonneg.mpr (cutVec_posimod E A B e)) (le_of_lt (hx_pos e))).mp hsum0
        ext e
        have he0 := hterm0 e (Finset.mem_univ e)
        have hsub0 : (cutVec E A e + cutVec E B e) -
            (cutVec E (A \ B) e + cutVec E (B \ A) e) = 0 :=
          (mul_eq_zero.mp he0).resolve_right (ne_of_gt (hx_pos e))
        simp only [Pi.add_apply]; linarith
      have hD1_𝒯s : A \ B ∈ 𝒯s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDiff1F,
          fun h => hsA (Finset.mem_sdiff.mp h).1, hD1_t⟩
      have hD2_𝒯s : B \ A ∈ 𝒯s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDiff2F,
          fun h => hsB (Finset.mem_sdiff.mp h).1, hD2_t⟩
      have hcr_lt_d1 : crossCount (A \ B) < crossCount A := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro C hC
          obtain ⟨hCℒ, hCcr⟩ := Finset.mem_filter.mp hC
          refine Finset.mem_filter.mpr ⟨hCℒ, ?_⟩
          have hCcr' : Crosses C (A \ B) := ⟨hCcr.2.1, hCcr.1, fun hd => hCcr.2.2 hd.symm⟩
          have hCA := crosses_of_crosses_sdiff_left hAB_cross (hℒ_lam C hCℒ B hB_ℒ) hCcr'
          exact ⟨hCA.2.1, hCA.1, fun hd => hCA.2.2 hd.symm⟩
        · intro hEq
          have hB_in : B ∈ ℒ.filter (fun C => Crosses A C) :=
            Finset.mem_filter.mpr ⟨hB_ℒ, hAB_cross⟩
          rw [← hEq, Finset.mem_filter] at hB_in
          exact hB_in.2.2.2 Finset.sdiff_disjoint
      have hcr_lt_d2 : crossCount (B \ A) < crossCount A := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro C hC
          obtain ⟨hCℒ, hCcr⟩ := Finset.mem_filter.mp hC
          refine Finset.mem_filter.mpr ⟨hCℒ, ?_⟩
          have hCcr' : Crosses C (B \ A) := ⟨hCcr.2.1, hCcr.1, fun hd => hCcr.2.2 hd.symm⟩
          have hCA := crosses_of_crosses_sdiff_right hAB_cross (hℒ_lam C hCℒ B hB_ℒ) hCcr'
          exact ⟨hCA.2.1, hCA.1, fun hd => hCA.2.2 hd.symm⟩
        · intro hEq
          have hB_in : B ∈ ℒ.filter (fun C => Crosses A C) :=
            Finset.mem_filter.mpr ⟨hB_ℒ, hAB_cross⟩
          rw [← hEq, Finset.mem_filter] at hB_in
          exact hB_in.2.1 Finset.sdiff_subset
      have hD1_span : cutVec E (A \ B) ∈ spanℒ := by
        by_contra h
        have hle := hA_min (A \ B) (Finset.mem_filter.mpr ⟨hD1_𝒯s, h⟩)
        omega
      have hD2_span : cutVec E (B \ A) ∈ spanℒ := by
        by_contra h
        have hle := hA_min (B \ A) (Finset.mem_filter.mpr ⟨hD2_𝒯s, h⟩)
        omega
      have hA_eq : cutVec E A = cutVec E (A \ B) + cutVec E (B \ A) - cutVec E B := by
        rw [hvec_eq]; abel
      exact hA_notspan (hA_eq ▸ Submodule.sub_mem _ (Submodule.add_mem _ hD1_span hD2_span)
        hB_span)

end LaminarUncrossing

end

end Papers.arxiv_2512_20180
