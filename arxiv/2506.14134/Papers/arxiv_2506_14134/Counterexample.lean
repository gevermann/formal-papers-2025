module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.StarFree
public import Papers.arxiv_2506_14134.GroupHierarchies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexample to `REG = RExt(Bool(SF ∪ G))` and Non-Vacuity Witnesses (arXiv:2506.14134)

This module formalizes Section 6 (`prop:counterexample`) of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`), together with
intended-domain joint-hypothesis non-vacuity witnesses for the main theorems of the paper:

- `counterexampleE`, `counterexampleF`: the two idempotent transformations in `T₄`
  (`Function.End (Fin 4)`).
- `counterexampleMonoid`: the 9-element submonoid `M = ⟨e, f⟩ ≤ T₄`.
- `counterexampleHom`: the surjective morphism `η : Bool* →* M` sending `true ↦ e`, `false ↦ f`.
- `counterexampleLang`: the regular language `η⁻¹(e)`.
- **Proposition 6.1 (`prop:counterexample`)**:
  `ext_boolClosure_starFree_groupLang_eq`, `counterexampleLang_notMem_ext_boolClosure`, and
  `rext_boolClosure_starFree_groupLang_ssubset_regular`.
- Non-degenerate intended-domain joint non-vacuity witnesses for Theorems 3.4, 3.6, 4.2, 5.1,
  Corollary 5.2, and Proposition 6.1.
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 1. The 9-element transformation monoid `M = ⟨e, f⟩ ≤ T₄` -/

/-- The transformation `e ∈ T₄` mapping `(0, 1, 2, 3) ↦ (0, 1, 0, 1)` (0-indexed for
`1 ↦ 1, 2 ↦ 2, 3 ↦ 1, 4 ↦ 2` in Proposition 6.1). -/
def counterexampleE : Function.End (Fin 4) := fun i ↦
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- The transformation `f ∈ T₄` mapping `(0, 1, 2, 3) ↦ (3, 2, 2, 3)` (0-indexed for
`1 ↦ 4, 2 ↦ 3, 3 ↦ 3, 4 ↦ 4` in Proposition 6.1). -/
def counterexampleF : Function.End (Fin 4) := fun i ↦
  match i with
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

/-- The submonoid `M = ⟨e, f⟩` of the full transformation monoid `T₄ = Function.End (Fin 4)`
(Proposition 6.1). -/
def counterexampleMonoid : Submonoid (Function.End (Fin 4)) :=
  Submonoid.closure ({counterexampleE, counterexampleF} : Set (Function.End (Fin 4)))

private theorem ce_mul_ce : counterexampleE * counterexampleE = counterexampleE := by
  funext i; fin_cases i <;> rfl

private theorem cf_mul_cf : counterexampleF * counterexampleF = counterexampleF := by
  funext i; fin_cases i <;> rfl

private theorem ce_cf_ce_cf_ce :
    counterexampleE * counterexampleF * counterexampleE * counterexampleF * counterexampleE =
      counterexampleE := by
  funext i; fin_cases i <;> rfl

private theorem cf_ce_cf_ce_cf :
    counterexampleF * counterexampleE * counterexampleF * counterexampleE * counterexampleF =
      counterexampleF := by
  funext i; fin_cases i <;> rfl

private theorem ce_ne_ce_cf_ce :
    counterexampleE ≠ counterexampleE * counterexampleF * counterexampleE := by
  intro h
  have h0 : counterexampleE 0 = (counterexampleE * counterexampleF * counterexampleE) 0 :=
    congrFun h 0
  exact absurd h0 (by decide)

private theorem counterexampleE_mem : counterexampleE ∈ counterexampleMonoid :=
  Submonoid.subset_closure (Or.inl rfl)

private theorem counterexampleF_mem : counterexampleF ∈ counterexampleMonoid :=
  Submonoid.subset_closure (Or.inr rfl)

/-- The morphism `η : Bool* →* M` sending `true ↦ e` and `false ↦ f` (Proposition 6.1). -/
def counterexampleHom : FreeMonoid Bool →* counterexampleMonoid :=
  FreeMonoid.lift fun b ↦
    if b then ⟨counterexampleE, counterexampleE_mem⟩ else ⟨counterexampleF, counterexampleF_mem⟩

/-- The regular language `η⁻¹(e)` of Proposition 6.1. -/
def counterexampleLang : Language Bool :=
  (counterexampleHom ∘ FreeMonoid.ofList) ⁻¹' {⟨counterexampleE, counterexampleE_mem⟩}

/-- Membership characterization for `counterexampleLang`. -/
theorem mem_counterexampleLang {w : List Bool} :
    w ∈ counterexampleLang ↔ (counterexampleHom (FreeMonoid.ofList w)).1 = counterexampleE := by
  change counterexampleHom (FreeMonoid.ofList w) = ⟨counterexampleE, counterexampleE_mem⟩ ↔ _
  exact Subtype.ext_iff

private theorem finite_counterexampleMonoid : Finite counterexampleMonoid := by
  have _ : Finite (Function.End (Fin 4)) := Pi.finite
  exact Subtype.finite

/-- `counterexampleLang` is a regular language. -/
theorem isRegular_counterexampleLang : counterexampleLang.IsRegular := by
  have _ : Finite counterexampleMonoid := finite_counterexampleMonoid
  exact isRegular_of_recognizes (M := counterexampleMonoid)
    (recognizes_iff.mpr ⟨counterexampleHom, {⟨counterexampleE, counterexampleE_mem⟩}, rfl⟩)

private def ceNonIdSet : Set (Function.End (Fin 4)) :=
  {counterexampleE,
   counterexampleE * counterexampleF,
   counterexampleE * counterexampleF * counterexampleE,
   counterexampleE * counterexampleF * counterexampleE * counterexampleF,
   counterexampleF,
   counterexampleF * counterexampleE,
   counterexampleF * counterexampleE * counterexampleF,
   counterexampleF * counterexampleE * counterexampleF * counterexampleE}

private def ceFullSet : Set (Function.End (Fin 4)) :=
  insert (1 : Function.End (Fin 4)) ceNonIdSet

private theorem ce_mul_mem_nonId {x : Function.End (Fin 4)} (hx : x ∈ ceFullSet) :
    counterexampleE * x ∈ ceNonIdSet := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by funext i; fin_cases i <;> rfl)
  · exact Or.inl (by funext i; fin_cases i <;> rfl)
  · exact Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))
  · exact Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))))
  · exact Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))
  · exact Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))))
  · exact Or.inl (by funext i; fin_cases i <;> rfl)

private theorem cf_mul_mem_nonId {x : Function.End (Fin 4)} (hx : x ∈ ceFullSet) :
    counterexampleF * x ∈ ceNonIdSet := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by funext i; fin_cases i <;> rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by funext i; fin_cases i <;> rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext i; fin_cases i <;> rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by funext i; fin_cases i <;> rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by funext i; fin_cases i <;> rfl)))))))

private theorem mem_ceFullSet_of_mem {x : Function.End (Fin 4)} (hx : x ∈ counterexampleMonoid) :
    x ∈ ceFullSet := by
  let L : Submonoid (Function.End (Fin 4)) :=
    { carrier := {a | ∀ y ∈ ceFullSet, a * y ∈ ceFullSet}
      one_mem' := fun y hy ↦ by rwa [one_mul]
      mul_mem' := fun ha hb y hy ↦ by rw [mul_assoc]; exact ha _ (hb y hy) }
  have hle : counterexampleMonoid ≤ L := by
    rw [counterexampleMonoid, Submonoid.closure_le]
    rintro g (rfl | rfl) y hy
    · exact Or.inr (ce_mul_mem_nonId hy)
    · exact Or.inr (cf_mul_mem_nonId hy)
  have h1 : x * 1 ∈ ceFullSet := hle hx 1 (Or.inl rfl)
  rwa [mul_one] at h1

private theorem counterexampleHom_surjective : Function.Surjective counterexampleHom := by
  rintro ⟨x, hx⟩
  let R : Submonoid (Function.End (Fin 4)) :=
    { carrier := Set.range (fun u : FreeMonoid Bool ↦ (counterexampleHom u).1)
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u * v, by simp⟩ }
  have hle : counterexampleMonoid ≤ R := by
    rw [counterexampleMonoid, Submonoid.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨FreeMonoid.of true, by simp [counterexampleHom]⟩
    · exact ⟨FreeMonoid.of false, by simp [counterexampleHom]⟩
  obtain ⟨u, hu⟩ := hle hx
  exact ⟨u, Subtype.ext hu⟩

private theorem counterexampleHom_ofList_mem_nonId {u : List Bool} (hu : u ≠ []) :
    (counterexampleHom (FreeMonoid.ofList u)).1 ∈ ceNonIdSet := by
  cases u with
  | nil => exact absurd rfl hu
  | cons c t =>
    have hmul : FreeMonoid.ofList (c :: t) = FreeMonoid.of c * FreeMonoid.ofList t := rfl
    rw [hmul, map_mul]
    have ht : (counterexampleHom (FreeMonoid.ofList t)).1 ∈ ceFullSet :=
      mem_ceFullSet_of_mem (counterexampleHom (FreeMonoid.ofList t)).2
    cases c
    · exact cf_mul_mem_nonId ht
    · exact ce_mul_mem_nonId ht

private theorem counterexampleE_mem_kernel :
    (⟨counterexampleE, counterexampleE_mem⟩ : counterexampleMonoid) ∈
      kernel counterexampleMonoid := by
  have _ : Finite counterexampleMonoid := finite_counterexampleMonoid
  have hI := isTwoSidedIdeal_iff.mp (kernel_isTwoSidedIdeal counterexampleMonoid)
  obtain ⟨x, hxI⟩ := hI.1
  let eM : counterexampleMonoid := ⟨counterexampleE, counterexampleE_mem⟩
  let fM : counterexampleMonoid := ⟨counterexampleF, counterexampleF_mem⟩
  have hyeI : eM * x ∈ kernel counterexampleMonoid := (hI.2 x hxI eM).1
  have hy_nonId : (eM * x).1 ∈ ceNonIdSet := ce_mul_mem_nonId (mem_ceFullSet_of_mem x.2)
  have hmem_of_eq : ∀ u v : counterexampleMonoid,
      u * (eM * x) * v = eM → eM ∈ kernel counterexampleMonoid := by
    intro u v huv
    rw [← huv]
    exact (hI.2 (u * (eM * x)) ((hI.2 (eM * x) hyeI u).1) v).2
  rcases hy_nonId with h | h | h | h | h | h | h | h
  · exact hmem_of_eq 1 1
      (Subtype.ext (by change 1 * (eM * x).1 * 1 = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq 1 (eM * fM * eM)
      (Subtype.ext (by change 1 * (eM * x).1 * _ = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq (eM * fM) 1
      (Subtype.ext (by change _ * (eM * x).1 * 1 = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq 1 eM
      (Subtype.ext (by change 1 * (eM * x).1 * _ = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq (eM * fM) (eM * fM * eM)
      (Subtype.ext (by change _ * (eM * x).1 * _ = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq (eM * fM) (fM * eM)
      (Subtype.ext (by change _ * (eM * x).1 * _ = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq eM eM
      (Subtype.ext (by change _ * (eM * x).1 * _ = _; rw [h]; funext i; fin_cases i <;> rfl))
  · exact hmem_of_eq eM 1
      (Subtype.ext (by change _ * (eM * x).1 * 1 = _; rw [h]; funext i; fin_cases i <;> rfl))

private theorem exists_mid_word_eq_efe {a b : Function.End (Fin 4)}
    (ha : a ∈ ceNonIdSet) (hb : b ∈ ceNonIdSet) (hab : a * b = counterexampleE) :
    ∃ w : List Bool,
      a * (counterexampleHom (FreeMonoid.ofList w)).1 * b =
        counterexampleE * counterexampleF * counterexampleE := by
  have ha_eM :
      a = counterexampleE ∨
      a = counterexampleE * counterexampleF ∨
      a = counterexampleE * counterexampleF * counterexampleE ∨
      a = counterexampleE * counterexampleF * counterexampleE * counterexampleF := by
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso
      have h0 := congrFun hab 0
      change counterexampleF (b 0) = 0 at h0
      have hne : counterexampleF (b 0) ≠ 0 := by generalize b 0 = x; fin_cases x <;> decide
      exact hne h0
    · exfalso
      have h0 := congrFun hab 0
      change counterexampleF (counterexampleE (b 0)) = 0 at h0
      have hne : counterexampleF (counterexampleE (b 0)) ≠ 0 := by
        generalize b 0 = x; fin_cases x <;> decide
      exact hne h0
    · exfalso
      have h0 := congrFun hab 0
      change counterexampleF (counterexampleE (counterexampleF (b 0))) = 0 at h0
      have hne : counterexampleF (counterexampleE (counterexampleF (b 0))) ≠ 0 := by
        generalize b 0 = x; fin_cases x <;> decide
      exact hne h0
    · exfalso
      have h0 := congrFun hab 0
      change counterexampleF (counterexampleE (counterexampleF (counterexampleE (b 0)))) = 0 at h0
      have hne :
          counterexampleF (counterexampleE (counterexampleF (counterexampleE (b 0)))) ≠ 0 := by
        generalize b 0 = x; fin_cases x <;> decide
      exact hne h0
  have hb_Me :
      b = counterexampleE ∨
      b = counterexampleF * counterexampleE ∨
      b = counterexampleE * counterexampleF * counterexampleE ∨
      b = counterexampleF * counterexampleE * counterexampleF * counterexampleE := by
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have h12 : (a * (counterexampleE * counterexampleF)) 1 =
          (a * (counterexampleE * counterexampleF)) 2 := by
        change a (counterexampleE (counterexampleF 1)) = a (counterexampleE (counterexampleF 2))
        rfl
      rw [hab] at h12
      exact absurd h12 (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso
      have h12 : (a * (counterexampleE * counterexampleF * counterexampleE * counterexampleF)) 1 =
          (a * (counterexampleE * counterexampleF * counterexampleE * counterexampleF)) 2 := by
        change a (counterexampleE (counterexampleF (counterexampleE (counterexampleF 1)))) =
          a (counterexampleE (counterexampleF (counterexampleE (counterexampleF 2))))
        rfl
      rw [hab] at h12
      exact absurd h12 (by decide)
    · exfalso
      have h12 : (a * counterexampleF) 1 = (a * counterexampleF) 2 := by
        change a (counterexampleF 1) = a (counterexampleF 2)
        rfl
      rw [hab] at h12
      exact absurd h12 (by decide)
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have h12 : (a * (counterexampleF * counterexampleE * counterexampleF)) 1 =
          (a * (counterexampleF * counterexampleE * counterexampleF)) 2 := by
        change a (counterexampleF (counterexampleE (counterexampleF 1))) =
          a (counterexampleF (counterexampleE (counterexampleF 2)))
        rfl
      rw [hab] at h12
      exact absurd h12 (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases ha_eM with rfl | rfl | rfl | rfl <;> rcases hb_Me with rfl | rfl | rfl | rfl
  · exact ⟨[false, true], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[false, true], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[true, false], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[true, false], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[false, true], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[false], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[true, false], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[true], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[true], by funext i; fin_cases i <;> rfl⟩
  · exact ⟨[], by funext i; fin_cases i <;> rfl⟩

/-! ### 2. Finite density and Proposition 6.1 (`prop:counterexample`) -/

private theorem hasDensity_zero_of_finite {α : Type} [Fintype α] [Nonempty α]
    {L : Language α} (hL : (L : Set (List α)).Finite) :
    HasDensity L 0 := by
  classical
  let B := hL.toFinset.sup List.length + 1
  have hfreq0 : ∀ k ≥ B, lengthFreq L k = 0 := by
    intro k hk
    rw [lengthFreq_eq]
    have hempty : (Finset.univ.filter fun w : Fin k → α ↦ List.ofFn w ∈ L) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have hle : (List.ofFn w).length ≤ hL.toFinset.sup List.length :=
        Finset.le_sup (f := List.length) (hL.mem_toFinset.mpr hw)
      rw [List.length_ofFn] at hle
      omega
    simp [hempty]
  have hbound : ∀ n ≥ B, densityAvg L n ≤ (B : ℝ) / (n : ℝ) := by
    intro n hn
    rw [densityAvg_eq, div_eq_inv_mul]
    gcongr
    have hsplit : Finset.range n = Finset.range B ∪ (Finset.range n \ Finset.range B) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hdisj : Disjoint (Finset.range B) (Finset.range n \ Finset.range B) :=
      Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ k ∈ Finset.range n \ Finset.range B, lengthFreq L k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      exact hfreq0 k (by omega)
    rw [htail, add_zero]
    calc
      ∑ k ∈ Finset.range B, lengthFreq L k ≤ ∑ _k ∈ Finset.range B, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ lengthFreq_le_one L k
      _ = (B : ℝ) := by simp
  rw [hasDensity_iff]
  refine squeeze_zero' (Eventually.of_forall (densityAvg_nonneg L))
    ((eventually_ge_atTop B).mono hbound) ?_
  simpa using (tendsto_const_nhds (x := (B : ℝ))).div_atTop tendsto_natCast_atTop_atTop

private theorem finite_list_length_lt {α : Type*} [Finite α] (B : ℕ) :
    {w : List α | w.length < B}.Finite := by
  have hsub : {w : List α | w.length < B} ⊆
      ⋃ j ∈ (Finset.range B : Set ℕ), Set.range (List.ofFn (α := α) (n := j)) := by
    intro w hw
    refine Set.mem_iUnion₂.mpr ⟨w.length, Finset.mem_range.mpr hw, ?_⟩
    exact ⟨fun i ↦ w[i.1], List.ofFn_getElem⟩
  exact (Set.Finite.biUnion (Finset.finite_toSet _) fun j _ ↦ Set.finite_range _).subset hsub

private theorem counterexampleHom_replicate {c : Bool} {n : ℕ} (hn : 1 ≤ n) :
    counterexampleHom (FreeMonoid.ofList (List.replicate n c)) =
      counterexampleHom (FreeMonoid.of c) := by
  have hpow : ∀ m : ℕ, FreeMonoid.ofList (List.replicate m c) = FreeMonoid.of c ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,
        show FreeMonoid.ofList (c :: List.replicate k c) =
          FreeMonoid.of c * FreeMonoid.ofList (List.replicate k c) from rfl,
        ih, pow_succ']
  rw [hpow n, map_pow]
  have hidem : counterexampleHom (FreeMonoid.of c) * counterexampleHom (FreeMonoid.of c) =
      counterexampleHom (FreeMonoid.of c) := by
    cases c
    · exact Subtype.ext cf_mul_cf
    · exact Subtype.ext ce_mul_ce
  clear hpow
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' => rw [pow_succ, ih (by omega), hidem]

private def expandWord (n : ℕ) (w : List Bool) : List Bool :=
  w.flatMap (List.replicate n)

private theorem counterexampleHom_expandWord {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    counterexampleHom (FreeMonoid.ofList (expandWord n w)) =
      counterexampleHom (FreeMonoid.ofList w) := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    have hcons : expandWord n (c :: t) = List.replicate n c ++ expandWord n t := rfl
    rw [hcons, FreeMonoid.ofList_append, map_mul, counterexampleHom_replicate hn, ih]
    exact (map_mul counterexampleHom (FreeMonoid.of c) (FreeMonoid.ofList t)).symm

private theorem groupHom_expandWord_eq_one {G : Type*} [Group G] [Fintype G]
    (φ : FreeMonoid Bool →* G) (w : List Bool) :
    φ (FreeMonoid.ofList (expandWord (Fintype.card G) w)) = 1 := by
  induction w with
  | nil => simp [expandWord]
  | cons c t ih =>
    simp only [expandWord, List.flatMap_cons, FreeMonoid.ofList_append, map_mul]
    have hrep : FreeMonoid.ofList (List.replicate (Fintype.card G) c) =
        FreeMonoid.of c ^ Fintype.card G := by
      generalize Fintype.card G = m
      induction m with
      | zero => rfl
      | succ k ihk =>
        rw [List.replicate_succ,
          show FreeMonoid.ofList (c :: List.replicate k c) =
            FreeMonoid.of c * FreeMonoid.ofList (List.replicate k c) from rfl,
          ihk, pow_succ']
    rw [hrep, map_pow, pow_card_eq_one, one_mul]
    exact ih

private theorem gd_inf_group_finite_of_le_counterexampleLang {L K : Language Bool}
    (hL : L ∈ generalisedDefinite Bool) (hK : K ∈ groupLang Bool)
    (hsub : L ⊓ K ≤ counterexampleLang) :
    ((L ⊓ K : Language Bool) : Set (List Bool)).Finite := by
  by_contra hinf
  rw [mem_generalisedDefinite_iff_normalForm] at hL
  obtain ⟨N, hN⟩ := hL
  rw [hasGDNormalForm_iff] at hN
  obtain ⟨E, F, hE, hF, hL_eq⟩ := hN
  have hL_invar : ∀ u v w w' : List Bool, N ≤ u.length → N ≤ v.length →
      (u ++ w ++ v ∈ L ↔ u ++ w' ++ v ∈ L) := by
    intro u v w w' hu hv
    rw [hL_eq]
    have hnotE : ∀ y : List Bool, u ++ y ++ v ∉ E := by
      intro y hy
      have hlt := hE _ hy
      simp only [List.length_append] at hlt
      omega
    have hmem : ∀ y : List Bool,
        u ++ y ++ v ∈ E + ⨆ p ∈ F, ({p.1} : Language Bool) * ⊤ * {p.2} ↔
          (u.take N, v.drop (v.length - N)) ∈ F := by
      intro y
      simp only [Language.mem_add, Language.mem_iSup, mem_prefixSuffixLang]
      constructor
      · rintro (h | ⟨⟨p₁, p₂⟩, hpF, z, hz⟩)
        · exact absurd h (hnotE y)
        · obtain ⟨hp₁, hp₂⟩ := hF (p₁, p₂) hpF
          have htake : p₁ = u.take N := by
            have ht := congrArg (List.take N) hz
            rw [List.append_assoc, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega), List.append_assoc,
              List.take_append_of_le_length hu] at ht
            exact ht
          have hdrop : p₂ = v.drop (v.length - N) := by
            have hrev : (p₁ ++ z ++ p₂).reverse = (u ++ y ++ v).reverse :=
              congrArg List.reverse hz
            simp only [List.reverse_append] at hrev
            have ht := congrArg (List.take N) hrev
            rw [List.take_append_of_le_length (by simp [hp₂]),
              List.take_of_length_le (by simp [hp₂]),
              List.take_append_of_le_length (by simp [hv])] at ht
            have hrev2 : p₂ = (v.reverse.take N).reverse := by
              rw [← ht, List.reverse_reverse]
            rw [hrev2, List.reverse_take]
            simp
          rwa [← htake, ← hdrop]
      · intro hmemF
        refine Or.inr ⟨(u.take N, v.drop (v.length - N)), hmemF,
          u.drop N ++ y ++ v.take (v.length - N), ?_⟩
        calc
          u.take N ++ (u.drop N ++ y ++ v.take (v.length - N)) ++ v.drop (v.length - N)
              = (u.take N ++ u.drop N) ++ y ++
                  (v.take (v.length - N) ++ v.drop (v.length - N)) := by
                simp only [List.append_assoc]
          _ = u ++ y ++ v := by rw [List.take_append_drop, List.take_append_drop]
    rw [hmem w, hmem w']
  have hex_long : ∃ z ∈ L ⊓ K, 2 * N + 2 ≤ z.length := by
    by_contra hall
    push Not at hall
    exact hinf ((finite_list_length_lt (2 * N + 2)).subset fun z hz ↦ hall z hz)
  obtain ⟨z, hzLK, hz_len⟩ := hex_long
  have hzL : z ∈ L := (mem_inf_lang.mp hzLK).1
  have hzK : z ∈ K := (mem_inf_lang.mp hzLK).2
  let u := z.take (N + 1)
  let v := z.drop (N + 1)
  have huv_eq : u ++ v = z := List.take_append_drop (N + 1) z
  have hu_len : u.length = N + 1 := List.length_take_of_le (by omega)
  have hv_len : N + 1 ≤ v.length := by
    rw [List.length_drop]
    omega
  have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len
  have hv_ne : v ≠ [] := by intro h; rw [h] at hv_len; simp at hv_len
  have ha_nonId : (counterexampleHom (FreeMonoid.ofList u)).1 ∈ ceNonIdSet :=
    counterexampleHom_ofList_mem_nonId hu_ne
  have hb_nonId : (counterexampleHom (FreeMonoid.ofList v)).1 ∈ ceNonIdSet :=
    counterexampleHom_ofList_mem_nonId hv_ne
  have hab : (counterexampleHom (FreeMonoid.ofList u)).1 *
      (counterexampleHom (FreeMonoid.ofList v)).1 = counterexampleE := by
    have hz_mem : z ∈ counterexampleLang := hsub hzLK
    rw [mem_counterexampleLang, ← huv_eq, FreeMonoid.ofList_append, map_mul] at hz_mem
    exact hz_mem
  obtain ⟨w, hw_efe⟩ := exists_mid_word_eq_efe ha_nonId hb_nonId hab
  rw [mem_groupLang_iff] at hK
  obtain ⟨G, _, _, hrecK⟩ := hK
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨φ, P, hK_eq⟩ := recognizes_iff.mp hrecK
  let w' := expandWord (Fintype.card G) w
  have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos
  have hw'_L : u ++ w' ++ v ∈ L := by
    have h1 : u ++ [] ++ v ∈ L := by simpa [huv_eq] using hzL
    exact (hL_invar u v [] w' (by omega) (by omega)).mp h1
  have hw'_K : u ++ w' ++ v ∈ K := by
    rw [← hK_eq] at hzK ⊢
    change φ (FreeMonoid.ofList (u ++ w' ++ v)) ∈ P
    change φ (FreeMonoid.ofList z) ∈ P at hzK
    rw [← huv_eq, FreeMonoid.ofList_append, map_mul] at hzK
    simp only [FreeMonoid.ofList_append, map_mul]
    rw [groupHom_expandWord_eq_one φ w, mul_one]
    exact hzK
  have hw'_ce : u ++ w' ++ v ∈ counterexampleLang := hsub ⟨hw'_L, hw'_K⟩
  rw [mem_counterexampleLang] at hw'_ce
  simp only [FreeMonoid.ofList_append, map_mul, Submonoid.coe_mul] at hw'_ce
  rw [counterexampleHom_expandWord hcard_pos w, hw_efe] at hw'_ce
  exact ce_ne_ce_cf_ce hw'_ce.symm

private theorem isRegular_isBoolClosed (α : Type) :
    IsBoolClosed {L : Language α | L.IsRegular} := by
  rw [isBoolClosed_iff]
  refine ⟨isRegular_of_recognizes (M := Unit) (recognizes_iff.mpr ⟨1, ∅, rfl⟩),
    fun _ h ↦ h.compl, fun _ h₁ _ h₂ ↦ h₁.add h₂⟩

/-- `Ext(Bool(SF_A ∪ G_A)) = Ext(Bool(GD_A ∪ G_A))` (used in Proposition 6.1 via Theorem 3.4). -/
theorem ext_boolClosure_starFree_groupLang_eq (α : Type) [Fintype α] [Nonempty α] :
    ext (boolClosure (starFree α ∪ groupLang α)) =
      ext (boolClosure (generalisedDefinite α ∪ groupLang α)) := by
  have hreg_gdg : ∀ L ∈ boolClosure (generalisedDefinite α ∪ groupLang α), L.IsRegular :=
    boolClosure_subset
      (Set.union_subset (fun _ h ↦ isRegular_of_mem_generalisedDefinite h)
        (fun _ h ↦ isRegular_of_mem_groupLang h))
      (isRegular_isBoolClosed α)
  apply Set.Subset.antisymm
  · have hsub : boolClosure (starFree α ∪ groupLang α) ⊆
        ext (boolClosure (generalisedDefinite α ∪ groupLang α)) := by
      have hBC : IsBoolClosed (ext (boolClosure (generalisedDefinite α ∪ groupLang α))) :=
        ext_isBoolClosed_of_isBoolClosed (boolClosure_isBoolClosed _)
          (fun _ h ↦ exists_density_of_isRegular (hreg_gdg _ h))
      refine boolClosure_subset ?_ hBC
      refine Set.union_subset ?_ ?_
      · calc
          starFree α ⊆ ext (starFree α) :=
            ext_extensive_of_regular fun _ h ↦ isRegular_of_mem_starFree h
          _ = ext (generalisedDefinite α) := ext_starFree_eq_ext_generalisedDefinite α
          _ ⊆ ext (boolClosure (generalisedDefinite α ∪ groupLang α)) :=
            ext_mono (Set.Subset.trans Set.subset_union_left (subset_boolClosure _))
      · calc
          groupLang α ⊆ boolClosure (generalisedDefinite α ∪ groupLang α) :=
            Set.Subset.trans Set.subset_union_right (subset_boolClosure _)
          _ ⊆ ext (boolClosure (generalisedDefinite α ∪ groupLang α)) :=
            ext_extensive_of_regular hreg_gdg
    calc
      ext (boolClosure (starFree α ∪ groupLang α))
          ⊆ ext (ext (boolClosure (generalisedDefinite α ∪ groupLang α))) := ext_mono hsub
      _ = ext (boolClosure (generalisedDefinite α ∪ groupLang α)) := ext_idemp _
  · exact ext_mono (boolClosure_mono (Set.union_subset_union_left _
      fun _ h ↦ generalisedDefinite_subset_starFree h))

/-- **Proposition 6.1 (`prop:counterexample`, first claim)**: `η⁻¹(e)` is
`Bool(SF_{Bool} ∪ G_{Bool})`-immeasurable. -/
theorem counterexampleLang_notMem_ext_boolClosure :
    counterexampleLang ∉ ext (boolClosure (starFree Bool ∪ groupLang Bool)) := by
  have _ : Finite counterexampleMonoid := finite_counterexampleMonoid
  rw [ext_boolClosure_starFree_groupLang_eq]
  intro hmeas
  obtain ⟨r, hr_pos, hr_dens⟩ := exists_pos_density_fiber_of_mem_kernel
    counterexampleHom counterexampleHom_surjective counterexampleE_mem_kernel
  have hdens_ce : HasDensity counterexampleLang r := hr_dens
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hmeas
  obtain ⟨K, hK_mem, M, _, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := hmeas r hr_pos
  have hK_fin : (K : Set (List Bool)).Finite := by
    obtain ⟨k, Lf, Kf, hLf, hKf, rfl⟩ := mem_boolClosure_union_dnf
      (generalisedDefinite_isBoolClosed Bool)
      (isLocalVariety_iff.mp (groupLang_isLocalVariety Bool)).2.1 hK_mem
    let S : Fin k → Set (List Bool) := fun i ↦ (Lf i ⊓ Kf i : Language Bool)
    have hK_eq : ((⨆ i : Fin k, Lf i ⊓ Kf i : Language Bool) : Set (List Bool)) =
        ⋃ i : Fin k, S i := by
      refine Set.ext fun w ↦ ?_
      rw [Set.mem_iUnion]
      exact Language.mem_iSup
    rw [hK_eq]
    refine Set.finite_iUnion fun i ↦ ?_
    refine gd_inf_group_finite_of_le_counterexampleLang (hLf i) (hKf i) ?_
    exact le_trans (le_iSup (fun j : Fin k ↦ Lf j ⊓ Kf j) i) hKL
  have hrK0 : rK = 0 := hrK.unique (hasDensity_zero_of_finite hK_fin)
  have hrM_ge : r ≤ rM := hdens_ce.mono hLM hrM
  linarith

/-- **Proposition 6.1 (`prop:counterexample`, second claim)**:
`RExt(Bool(SF_{Bool} ∪ G_{Bool})) ⊂ REG_{Bool}`. -/
theorem rext_boolClosure_starFree_groupLang_ssubset_regular :
    rext (boolClosure (starFree Bool ∪ groupLang Bool)) ⊂ {L : Language Bool | L.IsRegular} := by
  refine ⟨fun _ h ↦ (mem_rext_iff.mp h).2, fun hsub ↦ ?_⟩
  exact counterexampleLang_notMem_ext_boolClosure
    (mem_ext_iff.mpr (mem_rext_iff.mp (hsub isRegular_counterexampleLang)).1)

/-! ### 3. Intended-domain joint non-vacuity witnesses -/

/-- The nontrivial star-free language `true · Bool*` (words starting with `true`). -/
def startsWithTrueLang : Language Bool := ({[true]} : Language Bool) * ⊤

/-- The nontrivial group language of words over `Bool` with an even number of `true`s. -/
def evenTrueLang : Language Bool :=
  (FreeMonoid.lift (fun b : Bool ↦
    if b then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∘ FreeMonoid.ofList) ⁻¹' {1}

/-- Intended-domain joint non-vacuity witness for Theorems 3.4, 3.6, and 4.2: on `Bool`,
`startsWithTrueLang` is nontrivial (`[true] ∈ L`, `[false] ∉ L`), star-free, has an `H`-trivial
syntactic-monoid kernel, is `GD`-measurable, and `evenTrueLang` is a nontrivial group language
(`[] ∈ K`, `[true] ∉ K`) whose intersection with `startsWithTrueLang` satisfies probabilistic
independence `δ(L ∩ K) = δ(L) · δ(K)` with positive densities. -/
theorem intended_domain_starFree_group_independence_witness :
    [true] ∈ startsWithTrueLang ∧ [false] ∉ startsWithTrueLang ∧
    [] ∈ evenTrueLang ∧ [true] ∉ evenTrueLang ∧
    startsWithTrueLang ∈ starFree Bool ∧
    evenTrueLang ∈ groupLang Bool ∧
    startsWithTrueLang ∈ ext (generalisedDefinite Bool) ∧
    (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      HasDensity startsWithTrueLang r₁ ∧ HasDensity evenTrueLang r₂ ∧
      HasDensity (startsWithTrueLang ⊓ evenTrueLang) (r₁ * r₂)) := by
  have h1 : [true] ∈ startsWithTrueLang :=
    (mem_prefixLang (u := [true]) (w := [true])).mpr List.prefix_rfl
  have h2 : [false] ∉ startsWithTrueLang := by
    rw [startsWithTrueLang, mem_prefixLang]
    rintro ⟨r, hr⟩
    cases hr
  have h3 : [] ∈ evenTrueLang := by
    change FreeMonoid.lift _ (1 : FreeMonoid Bool) = 1
    exact map_one _
  have h4 : [true] ∉ evenTrueLang := by
    change FreeMonoid.lift (fun b : Bool ↦
      if b then Multiplicative.ofAdd (1 : ZMod 2) else 1) (FreeMonoid.of true) ≠ 1
    simp only [FreeMonoid.lift_eval_of, ↓reduceIte]
    decide
  have hsf : startsWithTrueLang ∈ starFree Bool :=
    generalisedDefinite_subset_starFree
      (mem_generalisedDefinite_iff_boolClosure.mpr (subset_boolClosure _ ⟨[true], Or.inl rfl⟩))
  have hgp : evenTrueLang ∈ groupLang Bool := by
    rw [mem_groupLang_iff]
    exact ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
      recognizes_iff.mpr ⟨_, {1}, rfl⟩⟩
  have hgd_meas : startsWithTrueLang ∈ ext (generalisedDefinite Bool) := by
    rw [← ext_starFree_eq_ext_generalisedDefinite]
    exact ext_extensive_of_regular (fun _ h ↦ isRegular_of_mem_starFree h) hsf
  have hr1 : HasDensity startsWithTrueLang (1 / 2 : ℝ) := by
    have hmul : startsWithTrueLang = ({[true]} : Language Bool) * ⊤ * {[]} := by
      ext w
      simp only [startsWithTrueLang, mem_prefixLang, mem_mul_singleton_mul, mem_top_lang,
        true_and, List.append_nil]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
    rw [hmul]
    simpa [Fintype.card_bool] using (hasDensity_top (α := Bool)).mul_singleton_mul [true] []
  have hr2 : HasDensity evenTrueLang (1 / 2 : ℝ) := by
    let φ : FreeMonoid Bool →* Multiplicative (ZMod 2) :=
      FreeMonoid.lift fun b : Bool ↦ if b then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hsurj : Function.Surjective φ := by
      intro g
      have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
        fin_cases g <;> decide
      rcases hg with h0 | h1
      · refine ⟨1, ?_⟩
        rw [map_one]
        exact Multiplicative.toAdd.injective (by simpa using h0.symm)
      · refine ⟨FreeMonoid.of true, ?_⟩
        simp only [φ, FreeMonoid.lift_eval_of, ↓reduceIte]
        exact Multiplicative.toAdd.injective (by simpa using h1.symm)
    simpa [evenTrueLang, φ] using hasDensity_group_fiber φ hsurj (1 : Multiplicative (ZMod 2))
  exact ⟨h1, h2, h3, h4, hsf, hgp, hgd_meas,
    1 / 2, 1 / 2, by norm_num, by norm_num, hr1, hr2,
    hasDensity_inf_starFree_groupLang hsf hgp hr1 hr2⟩

/-- Intended-domain joint non-vacuity witness for Theorem 5.1, Corollary 5.2, and Proposition 6.1
on `Bool`: strict inclusion `Gnil_{Bool}^{≤ 1} ⊂ Gnil_{Bool}^{≤ 2}`, strict measurability
hierarchy `RExt(Gnil_{Bool}^{≤ 1}) ⊂ RExt(Gnil_{Bool}^{≤ 2}) ⊂ RExt(G_{Bool})`, and the explicit
`Bool(SF_{Bool} ∪ G_{Bool})`-immeasurable regular language `counterexampleLang`. -/
theorem intended_domain_hierarchy_and_counterexample_witness :
    gnilLe Bool 1 ⊂ gnilLe Bool 2 ∧
    (rext (gnilLe Bool 1) ⊂ rext (gnilLe Bool 2) ∧
      rext (gnilLe Bool 2) ⊂ rext (groupLang Bool)) ∧
    counterexampleLang.IsRegular ∧
    counterexampleLang ∉ ext (boolClosure (starFree Bool ∪ groupLang Bool)) :=
  ⟨gnilLe_ssubset_succ (α := Bool) (by decide) (le_refl 1),
   rext_gnilLe_strict_hierarchy (α := Bool) (by decide) (le_refl 1),
   isRegular_counterexampleLang,
   counterexampleLang_notMem_ext_boolClosure⟩

end Papers.arxiv_2506_14134

end
