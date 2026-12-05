module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.InfoTheory
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Process Sample Space and KL-Divergence Bound (`lem:S`)

This module formalizes the random process setup (`main_proof.tex:85-109`) and Appendix A
(`appendix.tex:1-40`) of *Lower Bounds for Linear Operators* (`arXiv:2509.02730`) for any
`CompressedProcess` on a nonempty family `G ⊆ S^m` of linear operators.

## Main definitions

* `Sample`, `basePMF`: uniform sample space over `(M, X, ρ, j, r)` where `M ∈ G`, `X ∈ 𝔽₂ⁿ`,
  `ρ : Fin ℓ ↪ Fin m`, `j : Fin ℓ`, and `r : Bool`.
* `ZAliceTy`, `zAlice`, `bobPair`: the extracted random variables `Z_Alice` and
  `(Z_{ρ_j}, B_{ρ_j})`.

## Main results

* `condEntropy_pair_eq_sum`, `condEntropy_finset_restrict_le_sum`,
  `sum_condMutualInformation_prefix_eq`, `conditionalSnd_uniform_prod`: reusable entropy and
  conditioning lemmas.
* `expect_klDivBits_targetM_given_zAlice_le` and `lemma_S` (`lem:S`, `appendix.tex:5-40`):
  expected KL-divergence of `M_{ρ_j}` given `Z_Alice` from uniform on `S`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### General Entropy & Conditioning Helpers -/

/-- Conditional entropy given a pair `(A, B)` averages the conditional entropy given `B` across
each realization of `A`. -/
public theorem condEntropy_pair_eq_sum {Ω α β γ : Type*} [Fintype α] [Finite β] [Finite γ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condEntropy (ν.map fun ω ↦ ((A ω, B ω), C ω)) =
      ∑ a, ((ν.map A) a).toReal *
        condEntropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map fun ω ↦ (B ω, C ω)) := by
  have h1 := entropy_map_prodMk_eq_add_sum ν A (fun ω ↦ (B ω, C ω))
  have h2 := entropy_map_prodMk_eq_add_sum ν A B
  have hreassoc :
      entropy (ν.map fun ω ↦ ((A ω, B ω), C ω)) = entropy (ν.map fun ω ↦ (A ω, B ω, C ω)) :=
    entropy_map_eq_of_comp ν (F := fun ω ↦ (A ω, B ω, C ω))
      (e := (Equiv.prodAssoc α β γ).symm) (Equiv.prodAssoc α β γ).symm.injective (fun _ _ ↦ rfl)
  rw [condEntropy_eq_sub, PMF.map_comp]
  change entropy (ν.map fun ω ↦ ((A ω, B ω), C ω)) - entropy (ν.map fun ω ↦ (A ω, B ω)) = _
  rw [hreassoc, h1, h2]
  have hrhs :
      ∑ a, ((ν.map A) a).toReal *
          condEntropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map fun ω ↦ (B ω, C ω)) =
        (∑ a, ((ν.map A) a).toReal *
          entropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map fun ω ↦ (B ω, C ω))) -
        ∑ a, ((ν.map A) a).toReal *
          entropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map B) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [condEntropy_eq_sub, PMF.map_comp]
    change ((ν.map A) a).toReal *
      (entropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map fun ω ↦ (B ω, C ω)) -
        entropy ((conditionalSnd (ν.map fun ω ↦ (A ω, ω)) a).map B)) = _
    ring
  rw [hrhs]
  linarith

/-- Subadditivity of conditional entropy across coordinates in a finite set `R`. -/
public theorem condEntropy_finset_restrict_le_sum {Ω β ι γ : Type*}
    [Finite β] [Finite γ]
    (ν : PMF Ω) (obs : Ω → β) (f : Ω → ι → γ) (R : Finset ι) :
    condEntropy (ν.map fun ω ↦ (obs ω, fun i : R ↦ f ω i)) ≤
      ∑ i ∈ R, condEntropy (ν.map fun ω ↦ (obs ω, f ω i)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hEq : entropy (ν.map fun ω ↦ (obs ω, fun i : (∅ : Finset ι) ↦ f ω i)) =
        entropy (ν.map obs) := by
      refine entropy_map_eq_of_comp ν (F := obs)
        (e := fun b ↦ (b, fun i : (∅ : Finset ι) ↦ (Finset.notMem_empty i.1 i.2).elim))
        (fun _ _ h ↦ congrArg Prod.fst h) fun ω _ ↦ ?_
      refine Prod.ext rfl (funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim)
    rw [condEntropy_eq_sub, PMF.map_comp]
    change entropy (ν.map fun ω ↦ (obs ω, fun i : (∅ : Finset ι) ↦ f ω i)) -
      entropy (ν.map obs) ≤ 0
    linarith
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    -- Re-encode `(obs ω, f ω |_{insert a s})` as `((obs ω, f ω a), f ω |_s)`.
    let enc : (β × (↥(insert a s) → γ)) → ((β × γ) × (↥s → γ)) :=
      fun p ↦ ((p.1, p.2 ⟨a, Finset.mem_insert_self a s⟩),
        fun i ↦ p.2 ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
    have henc_inj : Function.Injective enc := by
      intro ⟨b₁, g₁⟩ ⟨b₂, g₂⟩ h
      simp only [enc, Prod.mk.injEq] at h
      refine Prod.ext h.1.1 (funext fun ⟨x, hx⟩ ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact h.1.2
      · exact congrFun h.2 ⟨x, hxs⟩
    have hE :
        entropy (ν.map fun ω ↦ ((obs ω, f ω a), fun i : ↥s ↦ f ω i)) =
          entropy (ν.map fun ω ↦ (obs ω, fun i : ↥(insert a s) ↦ f ω i)) :=
      entropy_map_eq_of_comp ν (F := fun ω ↦ (obs ω, fun i : ↥(insert a s) ↦ f ω i))
        (e := enc) henc_inj (fun _ _ ↦ rfl)
    have hdrop :
        condEntropy (ν.map fun ω ↦ ((obs ω, f ω a), fun i : ↥s ↦ f ω i)) ≤
          condEntropy (ν.map fun ω ↦ (obs ω, fun i : ↥s ↦ f ω i)) := by
      have hge := conditionalEntropy_map_fst_ge
        (ν.map fun ω ↦ ((obs ω, f ω a), fun i : ↥s ↦ f ω i)) Prod.fst
      rw [PMF.map_comp] at hge
      exact hge
    have hchain :
        condEntropy (ν.map fun ω ↦ (obs ω, fun i : ↥(insert a s) ↦ f ω i)) =
          condEntropy (ν.map fun ω ↦ (obs ω, f ω a)) +
            condEntropy (ν.map fun ω ↦ ((obs ω, f ω a), fun i : ↥s ↦ f ω i)) := by
      simp only [condEntropy_eq_sub, PMF.map_comp]
      change entropy (ν.map fun ω ↦ (obs ω, fun i : ↥(insert a s) ↦ f ω i)) - entropy (ν.map obs) =
        (entropy (ν.map fun ω ↦ (obs ω, f ω a)) - entropy (ν.map obs)) +
          (entropy (ν.map fun ω ↦ ((obs ω, f ω a), fun i : ↥s ↦ f ω i)) -
            entropy (ν.map fun ω ↦ (obs ω, f ω a)))
      linarith
    linarith

/-- Telescoping chain rule for mutual information along a prefix `Fin ℓ`:
`∑ j : Fin ℓ, I(A j; U | A_{<j}) = I(A; U)`. -/
public theorem sum_condMutualInformation_prefix_eq {Ω α β : Type*} [Finite α] [Finite β]
    {ℓ : ℕ} (ν : PMF Ω) (A : Ω → Fin ℓ → α) (U : Ω → β) :
    ∑ j : Fin ℓ,
        condMutualInformation (ν.map fun ω ↦
          ((fun k : Fin ℓ ↦ if k < j then some (A ω k) else none), A ω j, U ω)) =
      mutualInformation (ν.map fun ω ↦ (A ω, U ω)) := by
  classical
  -- Show by induction on `r ≤ ℓ` that the partial sum over `j < r` equals `I(A_{<r}; U)`.
  let pref (r : ℕ) (ω : Ω) : Fin ℓ → Option α :=
    fun k ↦ if k.1 < r then some (A ω k) else none
  have hstep (j : Fin ℓ) :
      mutualInformation (ν.map fun ω ↦ (pref (j.1 + 1) ω, U ω)) =
        mutualInformation (ν.map fun ω ↦ (pref j.1 ω, U ω)) +
          condMutualInformation (ν.map fun ω ↦ (pref j.1 ω, A ω j, U ω)) := by
    rw [← mutualInfo_map_prodMk_eq_add]
    have hreenc :
        mutualInfo (ν.map fun ω ↦ (pref (j.1 + 1) ω, U ω)) =
          mutualInfo (ν.map fun ω ↦ ((pref j.1 ω, A ω j), U ω)) := by
      have hswap1 := mutualInfo_map ν (pref (j.1 + 1)) U
      have hswap2 := mutualInfo_map ν (fun ω ↦ (pref j.1 ω, A ω j)) U
      let dec : (Fin ℓ → Option α) × α → (Fin ℓ → Option α) :=
        fun pa k ↦ if k = j then some pa.2 else pa.1 k
      have hdec_eq (ω : Ω) : pref (j.1 + 1) ω = dec (pref j.1 ω, A ω j) := by
        funext k
        simp only [pref, dec]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
          have hiff : k.1 < j.1 + 1 ↔ k.1 < j.1 := by omega
          simp [hkj, hiff]
      have hdec_inj : Set.InjOn dec (ν.map fun ω ↦ (pref j.1 ω, A ω j)).support := by
        rintro ⟨p₁, a₁⟩ h₁ ⟨p₂, a₂⟩ h₂ hEq
        obtain ⟨ω₁, _, hω₁⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
        obtain ⟨ω₂, _, hω₂⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
        have hp₁ : p₁ = pref j.1 ω₁ := (Prod.mk.inj hω₁).1.symm
        have hp₂ : p₂ = pref j.1 ω₂ := (Prod.mk.inj hω₂).1.symm
        have ha_eq : a₁ = a₂ := by
          have := congrFun hEq j
          simp only [dec, ite_true, Option.some.injEq] at this
          exact this
        refine Prod.ext (funext fun k ↦ ?_) ha_eq
        by_cases hkj : k = j
        · subst hkj; simp [hp₁, hp₂, pref]
        · have := congrFun hEq k
          simpa [dec, hkj] using this
      have he1 : entropy (ν.map (pref (j.1 + 1))) =
          entropy (ν.map fun ω ↦ (pref j.1 ω, A ω j)) := by
        have hcomp : ν.map (pref (j.1 + 1)) = (ν.map fun ω ↦ (pref j.1 ω, A ω j)).map dec := by
          rw [PMF.map_comp]
          exact congrArg (PMF.map · ν) (funext hdec_eq)
        rw [hcomp]
        exact entropy_map_of_injOn _ hdec_inj
      have he2 : entropy (ν.map fun ω ↦ (pref (j.1 + 1) ω, U ω)) =
          entropy (ν.map fun ω ↦ ((pref j.1 ω, A ω j), U ω)) := by
        have hcomp : (ν.map fun ω ↦ (pref (j.1 + 1) ω, U ω)) =
            (ν.map fun ω ↦ ((pref j.1 ω, A ω j), U ω)).map (Prod.map dec id) := by
          rw [PMF.map_comp]
          exact congrArg (PMF.map · ν) (funext fun ω ↦ Prod.ext (hdec_eq ω) rfl)
        rw [hcomp]
        refine entropy_map_of_injOn _ ?_
        rintro ⟨pa₁, u₁⟩ h₁ ⟨pa₂, u₂⟩ h₂ hEq
        simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
        have hp₁ : pa₁ ∈ (ν.map fun ω ↦ (pref j.1 ω, A ω j)).support := by
          obtain ⟨ω, hω, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj heq).1⟩
        have hp₂ : pa₂ ∈ (ν.map fun ω ↦ (pref j.1 ω, A ω j)).support := by
          obtain ⟨ω, hω, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj heq).1⟩
        exact Prod.ext (hdec_inj hp₁ hp₂ hEq.1) hEq.2
      rw [hswap1, hswap2, he1, he2]
    exact hreenc
  have hind : ∀ r (hr : r ≤ ℓ),
      ∑ j : Fin r, condMutualInformation (ν.map fun ω ↦
        (pref j.1 ω, A ω ⟨j.1, lt_of_lt_of_le j.2 hr⟩, U ω)) =
      mutualInformation (ν.map fun ω ↦ (pref r ω, U ω)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hconst : ∀ ω, pref 0 ω = fun _ ↦ none := fun _ ↦ funext fun k ↦ by simp [pref]
      rw [mutualInformation_map_eq]
      have he0 : entropy (ν.map (pref 0)) = 0 := by
        refine entropy_eq_zero_of_subsingleton_support _ fun x hx y hy ↦ ?_
        obtain ⟨ω₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        obtain ⟨ω₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        rw [hconst ω₁, hconst ω₂]
      have he1 : entropy (ν.map fun ω ↦ (pref 0 ω, U ω)) = entropy (ν.map U) :=
        entropy_map_eq_of_comp ν (F := U) (e := fun u ↦ (fun _ ↦ none, u))
          (fun _ _ h ↦ congrArg Prod.snd h) fun ω _ ↦ Prod.ext (hconst ω) rfl
      linarith
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hr)]
      exact (hstep ⟨r, hr⟩).symm
  have hfull := hind ℓ le_rfl
  have hfinal :
      mutualInformation (ν.map fun ω ↦ (pref ℓ ω, U ω)) =
        mutualInformation (ν.map fun ω ↦ (A ω, U ω)) := by
    rw [mutualInformation_map_eq, mutualInformation_map_eq]
    have hpeq (ω : Ω) : pref ℓ ω = fun k ↦ some (A ω k) :=
      funext fun k ↦ by simp [pref, k.2]
    have hinj : Function.Injective (fun (f : Fin ℓ → α) k ↦ some (f k)) :=
      fun f g h ↦ funext fun k ↦ Option.some.inj (congrFun h k)
    have he1 : entropy (ν.map (pref ℓ)) = entropy (ν.map A) :=
      entropy_map_eq_of_comp ν (F := A) (e := fun f k ↦ some (f k)) hinj fun ω _ ↦ hpeq ω
    have he2 : entropy (ν.map fun ω ↦ (pref ℓ ω, U ω)) = entropy (ν.map fun ω ↦ (A ω, U ω)) :=
      entropy_map_eq_of_comp ν (F := fun ω ↦ (A ω, U ω))
        (e := Prod.map (fun f k ↦ some (f k)) id) (hinj.prodMap Function.injective_id)
        fun ω _ ↦ Prod.ext (hpeq ω) rfl
    rw [he1, he2]
  rw [← hfinal, ← hfull]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Conditioning a uniform product distribution `α × β` on the first coordinate `a` gives
`a` paired with uniform `β`. -/
public theorem conditionalSnd_uniform_prod {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (a : α) :
    (conditionalSnd ((uniformOfFintype (α × β)).map fun p ↦ (p.1, p)) a).map Prod.snd =
      uniformOfFintype β := by
  classical
  have ha : (uniformOfFintype (α × β)).map Prod.fst a ≠ 0 := by
    rw [uniformOfFintype_prod_map_fst]
    exact (PMF.mem_support_iff _ _).mp (mem_support_uniformOfFintype a)
  ext b
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [conditionalSnd_map_prodMk_apply _ Prod.fst ha, uniformOfFintype_prod_map_fst,
    uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [ite_true]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.div_eq_inv_mul, inv_inv, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
  · intro ha'; exact absurd (Finset.mem_univ a) ha'

/-! ### Random Process Sample Space and Variables (`main_proof.tex:85-97`) -/

/-- Sample space `(M, X, ρ, j, r)` for the extracted random process:
`M ∈ G`, `X ∈ 𝔽₂ⁿ`, `ρ : Fin ℓ ↪ Fin m`, `j : Fin ℓ`, and independent coin `r : Bool`. -/
public abbrev Sample (n m ℓ : ℕ) (S : Finset (Fin n → ZMod 2))
    (G : Finset (Fin m → S)) : Type :=
  G × (Fin n → ZMod 2) × (Fin ℓ ↪ Fin m) × Fin ℓ × Bool

/-- Nonemptiness witness for `Sample n m ℓ S G` whenever `0 < ℓ < m` and `G` is nonempty. -/
public theorem sampleNonempty {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)}
    {G : Finset (Fin m → S)} (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hG : G.Nonempty) :
    Nonempty (Sample n m ℓ S G) :=
  ⟨(⟨hG.choose, hG.choose_spec⟩, fun _ ↦ 0, Fin.castLEEmb (Nat.le_of_lt hℓ_lt),
    ⟨0, hℓ_pos⟩, false)⟩

/-- Uniform base distribution over `Sample n m ℓ S G`. -/
@[expose] public noncomputable def basePMF {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)}
    {G : Finset (Fin m → S)} (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hG : G.Nonempty) :
    PMF (Sample n m ℓ S G) :=
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  uniformOfFintype (Sample n m ℓ S G)

/-- Type of `Z_Alice = (ρ, j, P_{ρ_{<j}}, M_{ρ_{<j}}, P_{ρ_j})`. -/
public abbrev ZAliceTy (n m ℓ : ℕ) (S : Finset (Fin n → ZMod 2)) (Msg : Type) : Type :=
  (Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S)) × Msg

section Process

variable {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
variable {U_ty Msg : Type}

/-- Linear operator component `M ∈ G` of a sample. -/
@[expose] public def sampleM (ω : Sample n m ℓ S G) : G := ω.1

/-- Input vector component `X ∈ 𝔽₂ⁿ` of a sample. -/
@[expose] public def sampleX (ω : Sample n m ℓ S G) : Fin n → ZMod 2 := ω.2.1

/-- Distinct coordinate sequence `ρ : Fin ℓ ↪ Fin m` of a sample. -/
@[expose] public def sampleRho (ω : Sample n m ℓ S G) : Fin ℓ ↪ Fin m := ω.2.2.1

/-- Random index `j : Fin ℓ` of a sample. -/
@[expose] public def sampleJ (ω : Sample n m ℓ S G) : Fin ℓ := ω.2.2.2.1

/-- Independent random coin `r : Bool` used when `B_{ρ_j} = false`. -/
@[expose] public def sampleR (ω : Sample n m ℓ S G) : Bool := ω.2.2.2.2

/-- Selected query coordinate `ρ_j ∈ [m]`. -/
@[expose] public def targetIdx (ω : Sample n m ℓ S G) : Fin m := sampleRho ω (sampleJ ω)

/-- Selected row `M_{ρ_j} ∈ S` (as a subtype element). -/
@[expose] public def targetMS (ω : Sample n m ℓ S G) : S := (sampleM ω).1 (targetIdx ω)

/-- Selected row `M_{ρ_j} ∈ 𝔽₂ⁿ`. -/
@[expose] public def targetM (ω : Sample n m ℓ S G) : Fin n → ZMod 2 := (targetMS ω).1

/-- Merlin's message `U(M, X)`. -/
@[expose] public def targetU (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G) : U_ty :=
  P.merlin (sampleM ω) (sampleX ω)

/-- Alice's compressed message `P_{ρ_j}` at the target coordinate. -/
@[expose] public def targetP (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G) : Msg :=
  P.alice (sampleM ω) (targetIdx ω)

/-- Bob's consistency flag `B_{ρ_j}`. -/
@[expose] public def targetB (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G) : Bool :=
  P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω)

/-- Bob's final output `Z_{ρ_j}`. -/
@[expose] public def targetZ (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G) : Bool :=
  P.output (sampleM ω) (sampleX ω) (targetIdx ω) (sampleR ω)

/-- Prefix data `(P_{ρ_{<j}}, M_{ρ_{<j}})` encoded non-dependently on `Fin ℓ`. -/
@[expose] public def prefixPM (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    Fin ℓ → Option (Msg × S) :=
  fun k ↦ if k < sampleJ ω then
    some (P.alice (sampleM ω) (sampleRho ω k), (sampleM ω).1 (sampleRho ω k))
  else none

/-- Prefix transcript `(ρ, j, P_{ρ_{<j}}, M_{ρ_{<j}})` without `P_{ρ_j}`. -/
@[expose] public def zPrefix (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    (Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S)) :=
  (sampleRho ω, sampleJ ω, prefixPM P ω)

/-- Alice's extracted random variable `Z_Alice = (ρ, j, P_{ρ_{<j}}, M_{ρ_{<j}}, P_{ρ_j})`
(`main_proof.tex:95`). -/
@[expose] public def zAlice (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    ZAliceTy n m ℓ S Msg :=
  (sampleRho ω, sampleJ ω, prefixPM P ω, targetP P ω)

/-- Bob's two-bit message `(Z_{ρ_j}, B_{ρ_j})`. -/
@[expose] public def bobPair (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    Bool × Bool :=
  (targetZ P ω, targetB P ω)

/-- Point mass of `basePMF` is uniform over `Sample n m ℓ S G`. -/
public theorem basePMF_apply (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hG : G.Nonempty)
    (ω : Sample n m ℓ S G) :
    basePMF hℓ_pos hℓ_lt hG ω = (Fintype.card (Sample n m ℓ S G) : ℝ≥0∞)⁻¹ := by
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  exact uniformOfFintype_apply ω

/-- Tuple projection lemma for `sampleM`. -/
public theorem sampleM_mk (M : G) (x : Fin n → ZMod 2) (ρ : Fin ℓ ↪ Fin m) (j : Fin ℓ) (r : Bool) :
    sampleM (M, x, ρ, j, r) = M := rfl

/-- Tuple projection lemma for `sampleRho`. -/
public theorem sampleRho_mk (M : G) (x : Fin n → ZMod 2) (ρ : Fin ℓ ↪ Fin m) (j : Fin ℓ)
    (r : Bool) :
    sampleRho (M, x, ρ, j, r) = ρ := rfl

/-- Tuple projection lemma for `sampleJ`. -/
public theorem sampleJ_mk (M : G) (x : Fin n → ZMod 2) (ρ : Fin ℓ ↪ Fin m) (j : Fin ℓ) (r : Bool) :
    sampleJ (M, x, ρ, j, r) = j := rfl

/-- Tuple projection lemma for `sampleR`. -/
public theorem sampleR_mk (M : G) (x : Fin n → ZMod 2) (ρ : Fin ℓ ↪ Fin m) (j : Fin ℓ) (r : Bool) :
    sampleR (M, x, ρ, j, r) = r := rfl

/-- Coordinate projection formula for `targetIdx`. -/
public theorem targetIdx_eq (ω : Sample n m ℓ S G) : targetIdx ω = sampleRho ω (sampleJ ω) := rfl

/-- Row projection formula for `targetMS`. -/
public theorem targetMS_eq (ω : Sample n m ℓ S G) :
    targetMS ω = (sampleM ω).1 (sampleRho ω (sampleJ ω)) := rfl

/-- Coercion of `targetMS` equals `targetM`. -/
public theorem targetM_eq_val (ω : Sample n m ℓ S G) : targetM ω = (targetMS ω).1 := rfl

/-- Evaluation formula for `targetU`. -/
public theorem targetU_eq (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    targetU P ω = P.merlin (sampleM ω) (sampleX ω) := rfl

/-- Evaluation formula for `targetP`. -/
public theorem targetP_eq (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G) :
    targetP P ω = P.alice (sampleM ω) (sampleRho ω (sampleJ ω)) := rfl

/-- Evaluation formula for `prefixPM` at coordinate `k`. -/
public theorem prefixPM_apply (P : CompressedProcess n m S G U_ty Msg) (ω : Sample n m ℓ S G)
    (k : Fin ℓ) :
    prefixPM P ω k = if k < sampleJ ω then
      some (P.alice (sampleM ω) (sampleRho ω k), (sampleM ω).1 (sampleRho ω k))
    else none := rfl

/-- When Bob's consistency flag holds, `bobPair P ω` equals `(bobDetOut, true)`. -/
public theorem bobPair_eq_of_bobFlag_true (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G)
    (h : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) = true) :
    bobPair P ω =
      (P.bobDetOut (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω), true) := by
  have hout := P.output_of_bobFlag_true (M := sampleM ω) (x := sampleX ω)
    (i := targetIdx ω) (r := sampleR ω) h
  exact Prod.ext hout h

/-- When Bob's consistency flag fails, `bobPair P ω` equals `(sampleR ω, false)`. -/
public theorem bobPair_eq_of_bobFlag_false (P : CompressedProcess n m S G U_ty Msg)
    (ω : Sample n m ℓ S G)
    (h : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) = false) :
    bobPair P ω = (sampleR ω, false) := by
  have hout := P.output_of_bobFlag_false (M := sampleM ω) (x := sampleX ω)
    (i := targetIdx ω) (r := sampleR ω) h
  exact Prod.ext hout h

/-! ### Lemma `lem:S` (`main_proof.tex:104-109`, `appendix.tex:5-40`) -/

/-- Prefix of `ρ : Fin ℓ ↪ Fin m` of length `j.1`. -/
private def rhoPrefix (j : Fin ℓ) (ρ : Fin ℓ ↪ Fin m) : Fin j.1 ↪ Fin m :=
  ⟨fun k ↦ ρ ⟨k.1, lt_trans k.2 j.2⟩, fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val (ρ.injective h); simpa using this)⟩

/-- Prefix of `ρ : Fin ℓ ↪ Fin m` of length `j.1 + 1` (up to and including `j`). -/
private def rhoLe (j : Fin ℓ) (ρ : Fin ℓ ↪ Fin m) : Fin (j.1 + 1) ↪ Fin m :=
  ⟨fun k ↦ ρ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val (ρ.injective h); simpa using this)⟩

/-- Remaining coordinate set `[m] \ im(p)` for a prefix embedding `p : Fin k ↪ Fin m`. -/
private def remSet {k : ℕ} (p : Fin k ↪ Fin m) : Finset (Fin m) :=
  Finset.univ \ Finset.univ.image p

private theorem card_remSet {k : ℕ} (p : Fin k ↪ Fin m) :
    (remSet p).card = m - k := by
  rw [remSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ p.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Under a uniform embedding `ρ : Fin ℓ ↪ Fin m`, conditioned on `rhoPrefix j ρ = p`, the
coordinate `ρ j` is uniform on `remSet p = [m] \ im(p)`. -/
private theorem conditionalSnd_rho_j_eq_uniform
    (hℓ_lt : ℓ < m) (j : Fin ℓ) (p : Fin j.1 ↪ Fin m) :
    let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
    have hrem : (remSet p).Nonempty := by
      rw [← Finset.card_pos, card_remSet]
      omega
    conditionalSnd
      ((uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j)) p =
      uniformOfFinset (remSet p) hrem := by
  classical
  let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
  have hrem : (remSet p).Nonempty := by
    rw [← Finset.card_pos, card_remSet]; omega
  -- Helper: swapping two elements outside `im(p)` bijects the fibers over `i₁` and `i₂`.
  have hcard_eq (i₁ i₂ : Fin m) (h₁ : i₁ ∈ remSet p) (h₂ : i₂ ∈ remSet p) :
      (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i₁).card =
      (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i₂).card := by
    let sw : (Fin ℓ ↪ Fin m) → (Fin ℓ ↪ Fin m) :=
      fun ρ ↦ ρ.trans (Equiv.swap i₁ i₂).toEmbedding
    have hnot1 : ∀ k : Fin j.1, p k ≠ i₁ := fun k hk ↦
      (Finset.mem_sdiff.mp h₁).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have hnot2 : ∀ k : Fin j.1, p k ≠ i₂ := fun k hk ↦
      (Finset.mem_sdiff.mp h₂).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have hsw_mem : ∀ ρ ∈ Finset.univ.filter (fun ρ : Fin ℓ ↪ Fin m ↦
        rhoPrefix j ρ = p ∧ ρ j = i₁),
        sw ρ ∈ Finset.univ.filter (fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i₂) := by
      intro ρ hρ
      obtain ⟨hp, hj⟩ : rhoPrefix j ρ = p ∧ ρ j = i₁ := by simpa using hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · apply Function.Embedding.ext; intro k
        have hpk : ρ ⟨k.1, lt_trans k.2 j.2⟩ = p k := congrArg (fun f : Fin j.1 ↪ Fin m ↦ f k) hp
        simp only [sw, rhoPrefix, Function.Embedding.trans_apply, hpk,
          Function.Embedding.coeFn_mk]
        exact Equiv.swap_apply_of_ne_of_ne (hnot1 k) (hnot2 k)
      · simp [sw, hj]
    have hsw_mem' : ∀ ρ ∈ Finset.univ.filter (fun ρ : Fin ℓ ↪ Fin m ↦
        rhoPrefix j ρ = p ∧ ρ j = i₂),
        sw ρ ∈ Finset.univ.filter (fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i₁) := by
      intro ρ hρ
      obtain ⟨hp, hj⟩ : rhoPrefix j ρ = p ∧ ρ j = i₂ := by simpa using hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · apply Function.Embedding.ext; intro k
        have hpk : ρ ⟨k.1, lt_trans k.2 j.2⟩ = p k := congrArg (fun f : Fin j.1 ↪ Fin m ↦ f k) hp
        simp only [sw, rhoPrefix, Function.Embedding.trans_apply, hpk,
          Function.Embedding.coeFn_mk]
        exact Equiv.swap_apply_of_ne_of_ne (hnot1 k) (hnot2 k)
      · simp [sw, hj]
    refine Finset.card_bij (fun ρ _ ↦ sw ρ) hsw_mem ?_ ?_
    · intro ρ₁ _ ρ₂ _ hEq
      apply Function.Embedding.ext; intro k
      have := congrArg (fun f : Fin ℓ ↪ Fin m ↦ Equiv.swap i₁ i₂ (f k)) hEq
      simpa [sw] using this
    · intro ρ hρ
      refine ⟨sw ρ, hsw_mem' ρ hρ, ?_⟩
      apply Function.Embedding.ext; intro k; simp [sw]
  -- Every `p : Fin j.1 ↪ Fin m` extends to some `ρ : Fin ℓ ↪ Fin m`.
  have hp_ext : ∃ ρ : Fin ℓ ↪ Fin m, rhoPrefix j ρ = p := by
    -- Extend `p` by mapping the remaining `ℓ - j.1` indices into `remSet p`.
    have hle : ℓ - j.1 ≤ (remSet p).card := by rw [card_remSet]; omega
    let eRem : Fin (remSet p).card ≃ remSet p :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (remSet p))).symm
    let f : Fin ℓ → Fin m := fun k ↦
      if hk : k.1 < j.1 then p ⟨k.1, hk⟩
      else (eRem ⟨k.1 - j.1, by omega⟩).1
    have hf_inj : Function.Injective f := by
      intro a b hab
      simp only [f] at hab
      by_cases ha : a.1 < j.1 <;> by_cases hb : b.1 < j.1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val (p.injective hab)
        exact Fin.ext this
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem := (eRem ⟨b.1 - j.1, by omega⟩).2
        exact absurd (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩)
          (Finset.mem_sdiff.mp hmem).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem := (eRem ⟨a.1 - j.1, by omega⟩).2
        exact absurd (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩)
          (Finset.mem_sdiff.mp hmem).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hsub := eRem.injective (Subtype.ext hab)
        have hval : a.1 - j.1 = b.1 - j.1 := congrArg Fin.val hsub
        exact Fin.ext (by omega)
    refine ⟨⟨f, hf_inj⟩, ?_⟩
    apply Function.Embedding.ext; intro k
    simp only [rhoPrefix, f, Function.Embedding.coeFn_mk]
    exact dite_eq_left k.2
  obtain ⟨ρ₀, hρ₀⟩ := hp_ext
  have hp_supp :
      p ∈ (((uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j)).map
        Prod.fst).support := by
    rw [PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨ρ₀, mem_support_uniformOfFintype ρ₀, hρ₀⟩
  -- For any `i`, the conditional mass is `card(fiber p i) / card(fiber p)`.
  have hfiber_zero (i : Fin m) (hi : i ∉ remSet p) :
      (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ρ _ ⟨hp, hj⟩
    rw [remSet, Finset.mem_sdiff, not_and_or, not_not] at hi
    rcases hi with h | him
    · exact h (Finset.mem_univ i)
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp him
      have hpk : ρ ⟨k.1, lt_trans k.2 j.2⟩ = i := by
        rw [← hk]; exact congrArg (fun f : Fin j.1 ↪ Fin m ↦ f k) hp
      have := congrArg Fin.val (ρ.injective (hpk.trans hj.symm))
      exact Nat.ne_of_lt k.2 this
  have hρ₀_mem : ρ₀ j ∈ remSet p := by
    by_contra hnot
    have h0 := hfiber_zero (ρ₀ j) hnot
    have hpos : 0 < (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦
        rhoPrefix j ρ = p ∧ ρ j = ρ₀ j).card :=
      Finset.card_pos.mpr ⟨ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ₀, rfl⟩⟩
    omega
  set c := (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = ρ₀ j).card
  have hc_pos : 0 < c :=
    Finset.card_pos.mpr ⟨ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ₀, rfl⟩⟩
  have htot :
      (Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p).card =
        (remSet p).card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ρ : Fin ℓ ↪ Fin m ↦ ρ j) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hcongr : ∀ i : Fin m,
        ((Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p).filter
          fun ρ ↦ ρ j = i).card = if i ∈ remSet p then c else 0 := by
      intro i
      rw [Finset.filter_filter]
      by_cases hi : i ∈ remSet p
      · rw [ite_eq_left hi]; exact hcard_eq i (ρ₀ j) hi hρ₀_mem
      · rw [ite_eq_right hi]; exact hfiber_zero i hi
    simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  -- Compare PMF values point-by-point.
  have hjoint_apply (i : Fin m) :
      ((uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j)) (p, i) =
        ((Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p ∧ ρ j = i).card : ℝ≥0∞) *
          (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) * _) (congrArg Finset.card ?_)
    ext ρ; simp [Prod.mk.injEq, eq_comm]
  have hmarg_apply :
      (((uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j)).map Prod.fst) p =
        ((Finset.univ.filter fun ρ : Fin ℓ ↪ Fin m ↦ rhoPrefix j ρ = p).card : ℝ≥0∞) *
          (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp_rw [uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) * _) (congrArg Finset.card ?_)
    ext ρ; simp [eq_comm]
  ext i
  rw [conditionalSnd_apply _ p hp_supp i, hjoint_apply i, hmarg_apply, htot, Nat.cast_mul,
    uniformOfFinset_apply]
  have hcard_ne : (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hrem_ne : ((remSet p).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrem.card_pos.ne'
  have hrem_top : ((remSet p).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases hi : i ∈ remSet p
  · rw [hcard_eq i (ρ₀ j) hi hρ₀_mem, ite_eq_left hi]
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (mul_ne_zero hrem_ne hc_ne))
        (Or.inl (ENNReal.mul_ne_top hrem_top hc_top)),
      ENNReal.mul_inv (Or.inl hrem_ne) (Or.inl hrem_top), inv_inv]
    calc (((remSet p).card : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹ * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)) *
            ((c : ℝ≥0∞) * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹)
        = ((remSet p).card : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) *
            ((Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) *
              (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹) := by ring
      _ = ((remSet p).card : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hc_ne hc_top, ENNReal.mul_inv_cancel hcard_ne hcard_top,
            mul_one, mul_one]
  · rw [hfiber_zero i hi, ite_eq_right hi, Nat.cast_zero, zero_mul, ENNReal.zero_div]

/-- Fixed-`j` entropy lower bound for `M_{ρ_j}` given `(ρ, P_{ρ_{<j}}, M_{ρ_{<j}})`:
`H(M_{ρ_j} | ρ, P_{ρ_{<j}}, M_{ρ_{<j}}) ≥
  log₂ |S| - (log₂(|S|^m / |G|) + j · log₂ |Msg|) / (m - j)`. -/
private theorem condEntropy_targetM_given_prefix_fixed_j
    [Fintype Msg]
    (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) (j : Fin ℓ) :
    let _ : Nonempty G := hG.to_subtype
    let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
    let ν : PMF (G × (Fin ℓ ↪ Fin m)) := uniformOfFintype (G × (Fin ℓ ↪ Fin m))
    Real.logb 2 S.card -
        (Real.logb 2 ((S.card ^ m : ℝ) / G.card) + (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg)) /
          (m - j.1 : ℝ) ≤
      condEntropy (ν.map fun mr ↦
        ((mr.2, fun k : Fin j.1 ↦
            (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
              mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))),
          (mr.1.1 (mr.2 j)).1)) := by
  classical
  let _ : Nonempty G := hG.to_subtype
  let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
  let ν : PMF (G × (Fin ℓ ↪ Fin m)) := uniformOfFintype (G × (Fin ℓ ↪ Fin m))
  let prefObs : G × (Fin ℓ ↪ Fin m) → Fin j.1 → Msg × S :=
    fun mr k ↦ (P.alice mr.1 (rhoPrefix j mr.2 k), mr.1.1 (rhoPrefix j mr.2 k))
  let B_le : G × (Fin ℓ ↪ Fin m) → (Fin j.1 ↪ Fin m) × Fin m × (Fin j.1 → Msg × S) :=
    fun mr ↦ (rhoPrefix j mr.2, mr.2 j, prefObs mr)
  -- Step A: Dropping `ρ_{>j}` preserves conditional entropy because `I(M_{ρ_j}; ρ | B_le) = 0`.
  have hdrop_suffix :
      condEntropy (ν.map fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1)) =
        condEntropy (ν.map fun mr ↦ (B_le mr, (mr.1.1 (mr.2 j)).1)) := by
    have hmi0 :
        condMutualInformation (ν.map fun mr ↦ (B_le mr, (mr.1.1 (mr.2 j)).1, mr.2)) = 0 := by
      -- Joint mass of `(B_le, M_{ρ_j}, ρ)` factors as `f(B_le, M_{ρ_j}) * g(B_le, ρ)`.
      let f : ((Fin j.1 ↪ Fin m) × Fin m × (Fin j.1 → Msg × S)) → (Fin n → ZMod 2) → ℝ≥0∞ :=
        fun b a ↦
          ((Finset.univ.filter fun M : G ↦
              (fun k : Fin j.1 ↦ (P.alice M (b.1 k), M.1 (b.1 k))) = b.2.2 ∧
              (M.1 b.2.1).1 = a).card : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹
      let g : ((Fin j.1 ↪ Fin m) × Fin m × (Fin j.1 → Msg × S)) → (Fin ℓ ↪ Fin m) → ℝ≥0∞ :=
        fun b r ↦ if rhoPrefix j r = b.1 ∧ r j = b.2.1 then
          (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹ else 0
      refine condMutualInfo_eq_zero_of_apply_eq_mul _ f g fun b a r ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [ν, uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
      by_cases hr : rhoPrefix j r = b.1 ∧ r j = b.2.1
      · dsimp only [g]
        rw [ite_eq_left hr]
        have hsum_r (M : G) :
            (∑ r' : Fin ℓ ↪ Fin m,
              if (b, a, r) = (B_le (M, r'), (M.1 (r' j)).1, r')
              then (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹
              else 0) =
            if (fun k : Fin j.1 ↦ (P.alice M (b.1 k), M.1 (b.1 k))) = b.2.2 ∧ (M.1 b.2.1).1 = a
            then (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹ else 0 := by
          rw [Finset.sum_eq_single r]
          · have hiff :
                ((b, a, r) = (B_le (M, r), (M.1 (r j)).1, r)) ↔
                  ((fun k : Fin j.1 ↦ (P.alice M (b.1 k), M.1 (b.1 k))) = b.2.2 ∧
                    (M.1 b.2.1).1 = a) := by
              conv_lhs => rw [show b = (b.1, b.2.1, b.2.2) from rfl]
              simp only [B_le, prefObs, Prod.mk.injEq, and_true, hr.1, hr.2, true_and, eq_comm]
            by_cases hM :
                (fun k : Fin j.1 ↦ (P.alice M (b.1 k), M.1 (b.1 k))) = b.2.2 ∧ (M.1 b.2.1).1 = a
            · rw [ite_eq_left (hiff.mpr hM), ite_eq_left hM]
            · rw [ite_eq_right (mt hiff.mp hM), ite_eq_right hM]
          · intro r' _ hr'
            refine ite_eq_right fun hEq ↦ hr' (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
          · intro h; exact absurd (Finset.mem_univ r) h
        simp_rw [hsum_r, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, f]
        ring
      · dsimp only [g]
        rw [ite_eq_right hr, mul_zero]
        refine Finset.sum_eq_zero fun M _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
        refine ite_eq_right fun hEq ↦ hr ?_
        have hr' : r' = r := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
        subst hr'
        have hB : B_le (M, r') = b := (Prod.mk.inj hEq).1.symm
        exact ⟨(Prod.mk.inj hB).1, (Prod.mk.inj (Prod.mk.inj hB).2).1⟩
    have hsub := condMutualInformation_eq_condEntropy_sub ν B_le
      (fun mr ↦ (mr.1.1 (mr.2 j)).1) Prod.snd
    rw [hmi0] at hsub
    have hreenc :
        condEntropy (ν.map fun mr ↦ ((B_le mr, mr.2), (mr.1.1 (mr.2 j)).1)) =
          condEntropy (ν.map fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1)) := by
      simp only [conditionalEntropy, PMF.map_comp]
      have he_inj :
          Function.Injective (fun p : (Fin ℓ ↪ Fin m) × (Fin j.1 → Msg × S) ↦
            ((rhoPrefix j p.1, p.1 j, p.2), p.1)) :=
        fun _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2
      have he1 : entropy (ν.map fun mr ↦ (B_le mr, mr.2)) =
          entropy (ν.map fun mr ↦ (mr.2, prefObs mr)) :=
        entropy_map_eq_of_comp ν (F := fun mr ↦ (mr.2, prefObs mr))
          (e := fun p ↦ ((rhoPrefix j p.1, p.1 j, p.2), p.1)) he_inj (fun _ _ ↦ rfl)
      have he2 : entropy (ν.map fun mr ↦ ((B_le mr, mr.2), (mr.1.1 (mr.2 j)).1)) =
          entropy (ν.map fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1)) :=
        entropy_map_eq_of_comp ν (F := fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1))
          (e := Prod.map (fun p ↦ ((rhoPrefix j p.1, p.1 j, p.2), p.1)) id)
          (he_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
      change entropy (ν.map fun mr ↦ ((B_le mr, mr.2), (mr.1.1 (mr.2 j)).1)) -
          entropy (ν.map fun mr ↦ (B_le mr, mr.2)) =
        entropy (ν.map fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1)) -
          entropy (ν.map fun mr ↦ (mr.2, prefObs mr))
      linarith
    linarith
  dsimp only
  rw [show (fun mr : G × (Fin ℓ ↪ Fin m) ↦
      ((mr.2, fun k : Fin j.1 ↦
          (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
            mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))), (mr.1.1 (mr.2 j)).1)) =
      (fun mr ↦ ((mr.2, prefObs mr), (mr.1.1 (mr.2 j)).1)) from rfl, hdrop_suffix]
  -- Step B: Condition on `(rhoPrefix j ρ, ρ j) = (p, i)`.
  have hB_reassoc :
      condEntropy (ν.map fun mr ↦ (B_le mr, (mr.1.1 (mr.2 j)).1)) =
        condEntropy (ν.map fun mr ↦ (((rhoPrefix j mr.2, mr.2 j), prefObs mr),
          (mr.1.1 (mr.2 j)).1)) := by
    simp only [conditionalEntropy, PMF.map_comp]
    have he1 : entropy (ν.map B_le) =
        entropy (ν.map fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), prefObs mr)) :=
      entropy_map_eq_of_comp ν (F := fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), prefObs mr))
        (e := Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _).injective (fun _ _ ↦ rfl)
    have he2 : entropy (ν.map fun mr ↦ (B_le mr, (mr.1.1 (mr.2 j)).1)) =
        entropy (ν.map fun mr ↦ (((rhoPrefix j mr.2, mr.2 j), prefObs mr), (mr.1.1 (mr.2 j)).1)) :=
      entropy_map_eq_of_comp ν
        (F := fun mr ↦ (((rhoPrefix j mr.2, mr.2 j), prefObs mr), (mr.1.1 (mr.2 j)).1))
        (e := Prod.map (Equiv.prodAssoc _ _ _) id)
        ((Equiv.prodAssoc _ _ _).injective.prodMap Function.injective_id) (fun _ _ ↦ rfl)
    change entropy (ν.map fun mr ↦ (B_le mr, (mr.1.1 (mr.2 j)).1)) - entropy (ν.map B_le) =
      entropy (ν.map fun mr ↦ (((rhoPrefix j mr.2, mr.2 j), prefObs mr), (mr.1.1 (mr.2 j)).1)) -
        entropy (ν.map fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), prefObs mr))
    linarith
  rw [hB_reassoc, condEntropy_pair_eq_sum ν (fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) prefObs
    (fun mr ↦ (mr.1.1 (mr.2 j)).1)]
  -- For any supported `(p, i)`, the conditional law on `M` is uniform on `G`!
  have hcond_M (pi_val : (Fin j.1 ↪ Fin m) × Fin m)
      (hpi : (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) pi_val ≠ 0) :
      (conditionalSnd (ν.map fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), mr)) pi_val).map Prod.fst =
        uniformOfFintype G := by
    ext M
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [conditionalSnd_map_prodMk_apply ν (fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) hpi,
      uniformOfFintype_apply]
    rw [Finset.sum_eq_single M]
    · simp only [ite_true]
      -- Pull out denominator `(ν.map ...) pi_val` and count `r` with `(rhoPrefix j r, r j) =
      -- pi_val`.
      have hmarg : (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) pi_val =
          ((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦
              (rhoPrefix j r, r j) = pi_val).card : ℝ≥0∞) *
            (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹ := by
        have hcomp : (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) =
            (uniformOfFintype (Fin ℓ ↪ Fin m)).map fun r ↦ (rhoPrefix j r, r j) := by
          rw [← uniformOfFintype_prod_map_snd (α := G) (β := Fin ℓ ↪ Fin m), PMF.map_comp]; rfl
        rw [hcomp, PMF.map_apply, tsum_fintype]
        simp_rw [uniformOfFintype_apply]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) * _) (congrArg Finset.card ?_)
        ext r; simp [eq_comm]
      have hnum : (∑ r : Fin ℓ ↪ Fin m,
            (if (rhoPrefix j r, r j) = pi_val then ν (M, r) else 0) /
              (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) pi_val) =
          (((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦
              (rhoPrefix j r, r j) = pi_val).card : ℝ≥0∞) *
            ((Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹)) /
            (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) pi_val := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ν, uniformOfFintype_apply, Fintype.card_prod,
          Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
            (Or.inl (ENNReal.natCast_ne_top _))]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hnum]
      rw [hmarg] at hpi ⊢
      have hcnt_ne : ((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦
          (rhoPrefix j r, r j) = pi_val).card : ℝ≥0∞) ≠ 0 := fun h0 ↦ by simp [h0] at hpi
      have hcnt_top : ((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦
          (rhoPrefix j r, r j) = pi_val).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hr_ne : (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hr_top : (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hcnt_ne) (Or.inl hcnt_top), inv_inv]
      calc (((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦ (rhoPrefix j r, r j) =
        pi_val).card : ℝ≥0∞)⁻¹ *
              (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)) *
            (((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦ (rhoPrefix j r, r j) =
              pi_val).card : ℝ≥0∞) *
              ((Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹))
          = (Fintype.card G : ℝ≥0∞)⁻¹ *
              (((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦ (rhoPrefix j r, r j) =
                pi_val).card : ℝ≥0∞)⁻¹ *
                ((Finset.univ.filter fun r : Fin ℓ ↪ Fin m ↦ (rhoPrefix j r, r j) =
                  pi_val).card : ℝ≥0∞)) *
              ((Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞) *
                (Fintype.card (Fin ℓ ↪ Fin m) : ℝ≥0∞)⁻¹) := by ring
        _ = (Fintype.card G : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.inv_mul_cancel hcnt_ne hcnt_top, ENNReal.mul_inv_cancel hr_ne hr_top,
              mul_one, mul_one]
    · intro M' _ hM'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hM']
    · intro hM; exact absurd (Finset.mem_univ M) hM
  -- Rewrite each term `(p, i)` using `hcond_M`.
  have hpi_law : (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) =
      (uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j) := by
    rw [← uniformOfFintype_prod_map_snd (α := G) (β := Fin ℓ ↪ Fin m), PMF.map_comp]; rfl
  let μ_pi := (uniformOfFintype (Fin ℓ ↪ Fin m)).map fun ρ ↦ (rhoPrefix j ρ, ρ j)
  have hsum_pi :
      ∑ pi_val, ((ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) pi_val).toReal *
          condEntropy ((conditionalSnd (ν.map fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), mr)) pi_val).map
            fun mr ↦ (prefObs mr, (mr.1.1 (mr.2 j)).1)) =
      ∑ p : Fin j.1 ↪ Fin m, ((μ_pi.map Prod.fst) p).toReal *
        ∑ i : Fin m, (conditionalSnd μ_pi p i).toReal *
          condEntropy ((uniformOfFintype G).map fun M ↦
            ((fun k : Fin j.1 ↦ (P.alice M (p k), M.1 (p k))), (M.1 i).1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd, hpi_law]
    by_cases hpi : μ_pi (p, i) = 0
    · rw [hpi]; simp
    · congr 1
      have hpi' : (ν.map fun mr ↦ (rhoPrefix j mr.2, mr.2 j)) (p, i) ≠ 0 := by
        rwa [hpi_law]
      set q := conditionalSnd (ν.map fun mr ↦ ((rhoPrefix j mr.2, mr.2 j), mr)) (p, i)
      have hmap_eq :
          q.map (fun mr ↦ (prefObs mr, (mr.1.1 (mr.2 j)).1)) =
            (q.map Prod.fst).map (fun M ↦
              ((fun k : Fin j.1 ↦ (P.alice M (p k), M.1 (p k))), (M.1 i).1)) := by
        rw [PMF.map_comp]
        refine map_congr_on_support q _ _ fun mr hmr ↦ ?_
        have hEq := eq_of_mem_support_conditionalSnd_map ν (fun mr ↦ (rhoPrefix j mr.2, mr.2 j))
          hpi' hmr
        have hp_eq : rhoPrefix j mr.2 = p := (Prod.mk.inj hEq).1
        have hi_eq : mr.2 j = i := (Prod.mk.inj hEq).2
        simp [prefObs, hp_eq, hi_eq]
      rw [hmap_eq, hcond_M (p, i) hpi']
  rw [hsum_pi]
  -- Step C: For each `p : Fin j.1 ↪ Fin m`, bound the inner average over `i ∈ remSet p` by
  -- subadditivity!
  have hinner (p : Fin j.1 ↪ Fin m) :
      Real.logb 2 S.card -
          (Real.logb 2 ((S.card ^ m : ℝ) / G.card) + (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg)) /
            (m - j.1 : ℝ) ≤
        ∑ i : Fin m, (conditionalSnd μ_pi p i).toReal *
          condEntropy ((uniformOfFintype G).map fun M ↦
            ((fun k : Fin j.1 ↦ (P.alice M (p k), M.1 (p k))), (M.1 i).1)) := by
    have hrem_ne : (remSet p).Nonempty := by rw [← Finset.card_pos, card_remSet]; omega
    have hcond_eq : conditionalSnd μ_pi p = uniformOfFinset (remSet p) hrem_ne :=
      conditionalSnd_rho_j_eq_uniform hℓ_lt j p
    rw [hcond_eq]
    have hcard_rem : ((remSet p).card : ℝ) = (m - j.1 : ℝ) := by
      have hmj : j.1 ≤ m := by omega
      rw [card_remSet, Nat.cast_sub hmj]
    have hrem_pos : (0 : ℝ) < (m - j.1 : ℝ) := by
      have : j.1 < m := by omega
      have : (j.1 : ℝ) < (m : ℝ) := by exact_mod_cast this
      linarith
    have havg :
        ∑ i : Fin m, ((uniformOfFinset (remSet p) hrem_ne) i).toReal *
            condEntropy ((uniformOfFintype G).map fun M ↦
              ((fun k : Fin j.1 ↦ (P.alice M (p k), M.1 (p k))), (M.1 i).1)) =
          (∑ i ∈ remSet p, condEntropy ((uniformOfFintype G).map fun M ↦
            ((fun k : Fin j.1 ↦ (P.alice M (p k), M.1 (p k))), (M.1 i).1))) / (m - j.1 : ℝ) := by
      rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
      conv_rhs => rw [← Finset.univ_inter (remSet p), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ remSet p
      · simp [uniformOfFinset_apply, hi, hcard_rem]
      · simp [uniformOfFinset_apply, hi]
    rw [havg]
    -- Apply subadditivity across `remSet p`.
    let obs : G → (Fin j.1 → Msg × S) := fun M k ↦ (P.alice M (p k), M.1 (p k))
    have hsubadd := condEntropy_finset_restrict_le_sum (uniformOfFintype G) obs
      (fun M i ↦ (M.1 i).1) (remSet p)
    -- Lower bound `condEntropy (obs, M|_{remSet p}) = H(obs, M|_{remSet p}) - H(obs)`.
    have hjoint_ge : Real.logb 2 G.card ≤
        entropy ((uniformOfFintype G).map fun M ↦ (obs M, fun i : remSet p ↦ (M.1 i).1)) := by
      have hinj : Function.Injective (fun M : G ↦ (obs M, fun i : remSet p ↦ (M.1 i).1)) := by
        intro M₁ M₂ hEq
        refine Subtype.ext (funext fun i ↦ Subtype.ext ?_)
        by_cases hi : i ∈ remSet p
        · exact congrFun (Prod.mk.inj hEq).2 ⟨i, hi⟩
        · rw [remSet, Finset.mem_sdiff, not_and_or, not_not] at hi
          rcases hi with h | him
          · exact absurd (Finset.mem_univ i) h
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp him
            exact congrArg Subtype.val (Prod.mk.inj (congrFun (Prod.mk.inj hEq).1 k)).2
      rw [entropy_map_of_injective _ hinj, entropy_uniform, Fintype.card_coe]
    have hobs_le : entropy ((uniformOfFintype G).map obs) ≤
        (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg) + (j.1 : ℝ) * Real.logb 2 S.card := by
      have hcard_obs : Fintype.card (Fin j.1 → Msg × S) =
          (Fintype.card Msg * S.card) ^ j.1 := by
        simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_coe]
      refine (entropy_le_log_card _).trans ?_
      rw [hcard_obs, Nat.cast_pow, Nat.cast_mul, Real.logb_pow]
      have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      rcases Nat.eq_zero_or_pos (Fintype.card Msg) with hM0 | hMpos
      · exfalso
        have : IsEmpty Msg := Fintype.card_eq_zero_iff.mp hM0
        exact this.false (P.alice ⟨hG.choose, hG.choose_spec⟩ ⟨0, by omega⟩)
      · have hM_pos : (0 : ℝ) < Fintype.card Msg := by exact_mod_cast hMpos
        rw [Real.logb_mul hM_pos.ne' hS_pos.ne']
        ring_nf; exact le_rfl
    have hcond_lb :
        Real.logb 2 G.card -
          ((j.1 : ℝ) * Real.logb 2 (Fintype.card Msg) + (j.1 : ℝ) * Real.logb 2 S.card) ≤
        condEntropy ((uniformOfFintype G).map fun M ↦ (obs M, fun i : remSet p ↦ (M.1 i).1)) := by
      rw [condEntropy_eq_sub, PMF.map_comp]
      change _ ≤ entropy ((uniformOfFintype G).map fun M ↦ (obs M, fun i : remSet p ↦ (M.1 i).1)) -
        entropy ((uniformOfFintype G).map obs)
      linarith
    have hG_pos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
    have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hlog_ratio :
        Real.logb 2 ((S.card ^ m : ℝ) / G.card) =
          (m : ℝ) * Real.logb 2 S.card - Real.logb 2 G.card := by
      rw [Real.logb_div (pow_ne_zero m hS_pos.ne') hG_pos.ne', Real.logb_pow]
    rw [le_div_iff₀ hrem_pos]
    have hbound :
        (Real.logb 2 S.card -
            (Real.logb 2 ((S.card ^ m : ℝ) / G.card) +
              (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg)) / (m - j.1 : ℝ)) * (m - j.1 : ℝ) =
          Real.logb 2 G.card -
            ((j.1 : ℝ) * Real.logb 2 (Fintype.card Msg) + (j.1 : ℝ) * Real.logb 2 S.card) := by
      rw [hlog_ratio]
      field_simp [hrem_pos.ne']
      ring
    linarith [hsubadd, hcond_lb]
  -- Average `hinner` over `p : Fin j.1 ↪ Fin m`.
  have hsum_one : ∑ p : Fin j.1 ↪ Fin m, ((μ_pi.map Prod.fst) p).toReal = 1 := sum_toReal _
  calc _ = ∑ p : Fin j.1 ↪ Fin m, ((μ_pi.map Prod.fst) p).toReal *
            (Real.logb 2 S.card -
              (Real.logb 2 ((S.card ^ m : ℝ) / G.card) +
                (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg)) / (m - j.1 : ℝ)) := by
          rw [← Finset.sum_mul, hsum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hinner p) ENNReal.toReal_nonneg

/-- **General `lem:S`** (`appendix.tex:5-40`) for any nonempty subset `G ⊆ S^m`:
`E_{z_Alice}[D(M_{ρ_j}|_{Z_Alice = z_Alice} ‖ U_S)] = log₂ |S| - H(M_{ρ_j} | Z_Alice)`
is at most `log₂(|S|^m / |G|) / (m - ℓ) + (1 + ℓ / (m - ℓ)) · log₂ |Msg|`. -/
public theorem expect_klDivBits_targetM_given_zAlice_le
    [Fintype Msg]
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    Real.logb 2 S.card - condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) ≤
      Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
        (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg) := by
  classical
  let _ : Nonempty (Sample n m ℓ S G) := sampleNonempty hℓ_pos hℓ_lt hG
  let _ : Nonempty G := hG.to_subtype
  let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
  set ν := basePMF hℓ_pos hℓ_lt hG
  -- Step 1: Peel off `targetP P ω` from `zAlice P ω = (zPrefix P ω, targetP P ω)`.
  have hpeel :
      condEntropy (ν.map fun ω ↦ (zPrefix P ω, targetM ω)) -
          condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) ≤
        Real.logb 2 (Fintype.card Msg) := by
    have hreassoc :
        condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) =
          condEntropy (ν.map fun ω ↦ ((zPrefix P ω, targetP P ω), targetM ω)) := by
      simp only [conditionalEntropy, PMF.map_comp]
      have he1 : entropy (ν.map (zAlice P)) =
          entropy (ν.map fun ω ↦ (zPrefix P ω, targetP P ω)) := by
        refine entropy_map_eq_of_comp ν (F := fun ω ↦ (zPrefix P ω, targetP P ω))
          (e := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)) ?_ (fun _ _ ↦ rfl)
        intro ⟨⟨r₁, j₁, f₁⟩, m₁⟩ ⟨⟨r₂, j₂, f₂⟩, m₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)) h.2.2.2
      have he2 : entropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) =
          entropy (ν.map fun ω ↦ ((zPrefix P ω, targetP P ω), targetM ω)) := by
        refine entropy_map_eq_of_comp ν (F := fun ω ↦ ((zPrefix P ω, targetP P ω), targetM ω))
          (e := Prod.map (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)) id) ?_ (fun _ _ ↦ rfl)
        refine Function.Injective.prodMap ?_ Function.injective_id
        intro ⟨⟨r₁, j₁, f₁⟩, m₁⟩ ⟨⟨r₂, j₂, f₂⟩, m₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)) h.2.2.2
      change entropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) - entropy (ν.map (zAlice P)) =
        entropy (ν.map fun ω ↦ ((zPrefix P ω, targetP P ω), targetM ω)) -
          entropy (ν.map fun ω ↦ (zPrefix P ω, targetP P ω))
      linarith
    rw [hreassoc, ← condMutualInformation_eq_condEntropy_sub]
    exact (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_le_log_card _)
  -- Step 2: Average `condEntropy (zPrefix, targetM)` over `j : Fin ℓ` and project to `(M, ρ)`.
  have havg_j :
      Real.logb 2 S.card -
          (Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
            ((ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg)) ≤
        condEntropy (ν.map fun ω ↦ (zPrefix P ω, targetM ω)) := by
    -- Project `ν` to `(j, (M, ρ))` (marginal is uniform!).
    let ν_JMR : PMF (Fin ℓ × (G × (Fin ℓ ↪ Fin m))) :=
      uniformOfFintype (Fin ℓ × (G × (Fin ℓ ↪ Fin m)))
    let proj : Sample n m ℓ S G → Fin ℓ × (G × (Fin ℓ ↪ Fin m)) :=
      fun ω ↦ (sampleJ ω, (sampleM ω, sampleRho ω))
    have hproj_law : ν.map proj = ν_JMR := by
      let e : Sample n m ℓ S G ≃ (Fin ℓ × (G × (Fin ℓ ↪ Fin m))) × ((Fin n → ZMod 2) × Bool) :=
        { toFun := fun ω ↦ ((sampleJ ω, (sampleM ω, sampleRho ω)), (sampleX ω, sampleR ω))
          invFun := fun p ↦ (p.1.2.1, p.2.1, p.1.2.2, p.1.1, p.2.2)
          left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl }
      have hcomp : ν.map proj = (ν.map e).map Prod.fst := by rw [PMF.map_comp]; rfl
      rw [hcomp, show ν = uniformOfFintype (Sample n m ℓ S G) from rfl,
        uniformOfFintype_map_equiv e, uniformOfFintype_prod_map_fst]
    let zPref' : Fin ℓ × (G × (Fin ℓ ↪ Fin m)) →
        (Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S)) :=
      fun p ↦ (p.2.2, p.1, fun k ↦
        if k < p.1 then some (P.alice p.2.1 (p.2.2 k), p.2.1.1 (p.2.2 k)) else none)
    have hmap_eq :
        (ν.map fun ω ↦ (zPrefix P ω, targetM ω)) =
          ν_JMR.map fun p ↦ (zPref' p, (p.2.1.1 (p.2.2 p.1)).1) := by
      rw [← hproj_law, PMF.map_comp]; rfl
    rw [hmap_eq]
    have hreassoc_j :
        condEntropy (ν_JMR.map fun p ↦ (zPref' p, (p.2.1.1 (p.2.2 p.1)).1)) =
          condEntropy (ν_JMR.map fun p ↦
            ((p.1, (p.2.2, fun k ↦
              if k < p.1 then some (P.alice p.2.1 (p.2.2 k), p.2.1.1 (p.2.2 k)) else none)),
              (p.2.1.1 (p.2.2 p.1)).1)) := by
      simp only [conditionalEntropy, PMF.map_comp]
      let sw : (Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S)) →
          Fin ℓ × ((Fin ℓ ↪ Fin m) × (Fin ℓ → Option (Msg × S))) :=
        fun q ↦ (q.2.1, (q.1, q.2.2))
      have hsw_inj : Function.Injective sw := by
        intro ⟨r₁, j₁, f₁⟩ ⟨r₂, j₂, f₂⟩ h
        simp only [sw, Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
      have he1 := entropy_map_eq_of_comp ν_JMR (F := zPref') (e := sw) hsw_inj (fun _ _ ↦ rfl)
      have he2 : entropy (ν_JMR.map fun p ↦ (sw (zPref' p), (p.2.1.1 (p.2.2 p.1)).1)) =
          entropy (ν_JMR.map fun p ↦ (zPref' p, (p.2.1.1 (p.2.2 p.1)).1)) :=
        entropy_map_eq_of_comp ν_JMR
          (F := fun p ↦ (zPref' p, (p.2.1.1 (p.2.2 p.1)).1))
          (e := Prod.map sw id) (hsw_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
      change entropy (ν_JMR.map fun p ↦ (zPref' p, (p.2.1.1 (p.2.2 p.1)).1)) -
          entropy (ν_JMR.map zPref') =
        entropy (ν_JMR.map fun p ↦ (sw (zPref' p), (p.2.1.1 (p.2.2 p.1)).1)) -
          entropy (ν_JMR.map fun p ↦ sw (zPref' p))
      linarith
    rw [hreassoc_j, condEntropy_pair_eq_sum ν_JMR Prod.fst
      (fun p ↦ (p.2.2, fun k ↦
        if k < p.1 then some (P.alice p.2.1 (p.2.2 k), p.2.1.1 (p.2.2 k)) else none))
      (fun p ↦ (p.2.1.1 (p.2.2 p.1)).1)]
    have hterm_ge (j : Fin ℓ) :
        Real.logb 2 S.card -
            (Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
              ((ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg)) ≤
          condEntropy ((conditionalSnd (ν_JMR.map fun p ↦ (p.1, p)) j).map fun p ↦
            ((p.2.2, fun k ↦
              if k < p.1 then some (P.alice p.2.1 (p.2.2 k), p.2.1.1 (p.2.2 k)) else none),
              (p.2.1.1 (p.2.2 p.1)).1)) := by
      have hj_ne : ν_JMR.map Prod.fst j ≠ 0 := by
        rw [uniformOfFintype_prod_map_fst]
        exact (PMF.mem_support_iff _ _).mp (mem_support_uniformOfFintype j)
      set qj := conditionalSnd (ν_JMR.map fun p ↦ (p.1, p)) j
      have hqj_snd : qj.map Prod.snd = uniformOfFintype (G × (Fin ℓ ↪ Fin m)) :=
        conditionalSnd_uniform_prod j
      -- On `qj`, `p.1 = j` and the option-encoded prefix maps injectively to `Fin j.1 → Msg × S`.
      have hmap_j :
          (qj.map fun p ↦ ((p.2.2, fun k ↦
              if k < p.1 then some (P.alice p.2.1 (p.2.2 k), p.2.1.1 (p.2.2 k)) else none),
              (p.2.1.1 (p.2.2 p.1)).1)) =
            (uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              ((mr.2, fun k ↦
                if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none),
                (mr.1.1 (mr.2 j)).1) := by
        rw [← hqj_snd, PMF.map_comp]
        refine map_congr_on_support qj _ _ fun p hp ↦ ?_
        have hp1 : p.1 = j := eq_of_mem_support_conditionalSnd_map ν_JMR Prod.fst hj_ne hp
        simp [hp1]
      rw [hmap_j]
      -- Re-encode `Fin ℓ → Option (Msg × S)` (for fixed `j`) as `Fin j.1 → Msg × S`.
      let embOpt : (Fin ℓ ↪ Fin m) × (Fin j.1 → Msg × S) →
          (Fin ℓ ↪ Fin m) × (Fin ℓ → Option (Msg × S)) :=
        fun pf ↦ (pf.1, fun k ↦ if hk : k < j then some (pf.2 ⟨k.1, hk⟩) else none)
      have hemb_inj : Function.Injective embOpt := by
        intro ⟨r₁, f₁⟩ ⟨r₂, f₂⟩ hEq
        simp only [embOpt, Prod.mk.injEq] at hEq
        refine Prod.ext hEq.1 (funext fun k ↦ ?_)
        have hk := congrFun hEq.2 ⟨k.1, lt_trans k.2 j.2⟩
        have hlt : (⟨k.1, lt_trans k.2 j.2⟩ : Fin ℓ) < j := k.2
        simp only [hlt, ↓reduceDIte, Option.some.injEq] at hk
        exact hk
      have hcond_eq :
          condEntropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
            ((mr.2, fun k ↦
              if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none),
              (mr.1.1 (mr.2 j)).1)) =
          condEntropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
            ((mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))),
              (mr.1.1 (mr.2 j)).1)) := by
        simp only [conditionalEntropy, PMF.map_comp]
        have he1 :
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              (mr.2, fun k ↦
                if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none)) =
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              (mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩)))) :=
          entropy_map_eq_of_comp (uniformOfFintype (G × (Fin ℓ ↪ Fin m)))
            (F := fun mr ↦ (mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))))
            (e := embOpt) hemb_inj (fun mr _ ↦ Prod.ext rfl (funext fun k ↦ by
              by_cases hk : k < j <;> simp [embOpt, hk]))
        have he2 :
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              ((mr.2, fun k ↦
                if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none),
                (mr.1.1 (mr.2 j)).1)) =
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              ((mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))), (mr.1.1 (mr.2 j)).1)) :=
          entropy_map_eq_of_comp (uniformOfFintype (G × (Fin ℓ ↪ Fin m)))
            (F := fun mr ↦ ((mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))), (mr.1.1 (mr.2 j)).1))
            (e := Prod.map embOpt id) (hemb_inj.prodMap Function.injective_id)
            (fun mr _ ↦ Prod.ext (Prod.ext rfl (funext fun k ↦ by
              by_cases hk : k < j <;> simp [embOpt, hk])) rfl)
        change entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              ((mr.2, fun k ↦
                if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none),
                (mr.1.1 (mr.2 j)).1)) -
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              (mr.2, fun k ↦
                if k < j then some (P.alice mr.1 (mr.2 k), mr.1.1 (mr.2 k)) else none)) =
          entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              ((mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))), (mr.1.1 (mr.2 j)).1)) -
            entropy ((uniformOfFintype (G × (Fin ℓ ↪ Fin m))).map fun mr ↦
              (mr.2, fun k : Fin j.1 ↦
                (P.alice mr.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩),
                  mr.1.1 (mr.2 ⟨k.1, lt_trans k.2 j.2⟩))))
        linarith
      rw [hcond_eq]
      have hfixed := condEntropy_targetM_given_prefix_fixed_j hℓ_lt hS hG P j
      -- Monotonicity: `j < ℓ < m` gives `1 / (m - j) ≤ 1 / (m - ℓ)` and
      -- `j / (m - j) ≤ ℓ / (m - ℓ)`.
      have hG_le : (G.card : ℝ) ≤ S.card ^ m := by
        have hsub : G.card ≤ Fintype.card (Fin m → S) := Finset.card_le_univ G
        have hcard : Fintype.card (Fin m → S) = S.card ^ m := by
          simp [Fintype.card_pi, Fintype.card_coe]
        exact_mod_cast hsub.trans_eq hcard
      have hratio_ge : (1 : ℝ) ≤ (S.card ^ m : ℝ) / G.card :=
        (one_le_div (by exact_mod_cast hG.card_pos)).mpr hG_le
      have hlog_ratio_nn : 0 ≤ Real.logb 2 ((S.card ^ m : ℝ) / G.card) :=
        Real.logb_nonneg (by norm_num) hratio_ge
      have hMsg_pos : 1 ≤ Fintype.card Msg := by
        have : Nonempty Msg := ⟨P.alice ⟨hG.choose, hG.choose_spec⟩ ⟨0, by omega⟩⟩
        exact Fintype.card_pos
      have hlog_Msg_nn : 0 ≤ Real.logb 2 (Fintype.card Msg) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hMsg_pos)
      have hden1 : (0 : ℝ) < (m - ℓ : ℝ) := by
        have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
        linarith
      have hden_le : (m - ℓ : ℝ) ≤ (m - j.1 : ℝ) := by
        have : (j.1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast j.2.le
        linarith
      have hj_le : (j.1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast j.2.le
      have hfrac1 :
          Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - j.1 : ℝ) ≤
            Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) :=
        div_le_div_of_nonneg_left hlog_ratio_nn hden1 hden_le
      have hfrac2 :
          (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg) / (m - j.1 : ℝ) ≤
            ((ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ (Nat.cast_nonneg ℓ) hj_le hden1 hden_le) hlog_Msg_nn
      have hadd_div :
          (Real.logb 2 ((S.card ^ m : ℝ) / G.card) +
              (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg)) / (m - j.1 : ℝ) =
            Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - j.1 : ℝ) +
              (j.1 : ℝ) * Real.logb 2 (Fintype.card Msg) / (m - j.1 : ℝ) :=
        add_div _ _ _
      linarith
    have hsum1 : ∑ j : Fin ℓ, ((ν_JMR.map Prod.fst) j).toReal = 1 := sum_toReal _
    calc _ = ∑ j : Fin ℓ, ((ν_JMR.map Prod.fst) j).toReal *
              (Real.logb 2 S.card -
                (Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
                  ((ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg))) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hterm_ge j) ENNReal.toReal_nonneg
  linarith

/-- **Lemma (`lem:S`, `main_proof.tex:104-109`, `appendix.tex:5-40`)**:
When `G = Finset.univ` (`M_1, ..., M_m` i.i.d. uniform in `S`), `ℓ ≤ m / 100`,
`Msg = FixedPath s t`, and `s ≥ 4`, `t ≥ 2`, we have `I(M_{ρ_j}; Z_Alice) ≤ 3 t log₂ s`. -/
public theorem lemma_S {s t : ℕ}
    (hs : 4 ≤ s) (ht : 2 ≤ t)
    (hℓ_pos : 0 < ℓ) (hℓ_bound : 100 * ℓ ≤ m) (hS : S.Nonempty)
    (P : CompressedProcess n m S Finset.univ U_ty (FixedPath s t)) :
    have hℓ_lt : ℓ < m := by omega
    have hG : (Finset.univ : Finset (Fin m → S)).Nonempty :=
      ⟨fun _ ↦ ⟨hS.choose, hS.choose_spec⟩, Finset.mem_univ _⟩
    let ν := basePMF hℓ_pos hℓ_lt hG
    mutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω)) ≤
      3 * (t : ℝ) * Real.logb 2 s := by
  classical
  dsimp only
  have hℓ_lt : ℓ < m := by omega
  have hG : (Finset.univ : Finset (Fin m → S)).Nonempty :=
    ⟨fun _ ↦ ⟨hS.choose, hS.choose_spec⟩, Finset.mem_univ _⟩
  let _ : Nonempty (Sample n m ℓ S Finset.univ) := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  -- Under `G = univ`, `targetM` is uniform on `S`, so `H(targetM) = log₂ |S|`.
  have htargetM_unif : ν.map targetM = uniformOfFinset S hS := by
    have hcard_S : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    ext a
    rw [PMF.map_apply, tsum_fintype, uniformOfFinset_apply]
    -- Count samples with `targetM ω = a`: for fixed `(X, ρ, j, r)`, coordinate `ρ j` equals `a`.
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha]
      have hbij :
          (Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ targetM ω = a).card *
              S.card =
            Fintype.card (Sample n m ℓ S Finset.univ) := by
        let f : {ω : Sample n m ℓ S Finset.univ // targetM ω = a} × S ≃
            Sample n m ℓ S Finset.univ :=
          { toFun := fun ⟨⟨ω, _⟩, v⟩ ↦
              (⟨Function.update (sampleM ω).1 (targetIdx ω) v, Finset.mem_univ _⟩, ω.2)
            invFun := fun ω ↦
              (⟨(⟨Function.update (sampleM ω).1 (targetIdx ω) ⟨a, ha⟩, Finset.mem_univ _⟩, ω.2),
                by simp [targetM, targetMS, sampleM, targetIdx, sampleRho, sampleJ]⟩,
                targetMS ω)
            left_inv := fun ⟨⟨ω, hω⟩, v⟩ ↦ by
              refine Prod.ext (Subtype.ext ?_) ?_
              · refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
                by_cases hi : i = targetIdx ω
                · subst hi
                  simp only [sampleM, targetIdx, sampleRho, sampleJ, Function.update_self]
                  exact Subtype.ext hω.symm
                · simp only [sampleM, targetIdx, sampleRho, sampleJ] at hi ⊢
                  rw [Function.update_of_ne hi, Function.update_of_ne hi]
              · simp [targetMS, sampleM, targetIdx, sampleRho, sampleJ]
            right_inv := fun ω ↦ by
              refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
              by_cases hi : i = targetIdx ω
              · subst hi; simp [sampleM, targetIdx, targetMS, sampleRho, sampleJ]
              · simp only [sampleM, targetIdx, sampleRho, sampleJ] at hi ⊢
                rw [Function.update_of_ne hi, Function.update_of_ne hi] }
        have hc := Fintype.card_congr f
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype] at hc
        exact hc
      simp_rw [ν, basePMF, uniformOfFintype_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilter_eq :
          (Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ a = targetM ω).card =
          (Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ targetM ω = a).card := by
        congr 1; ext ω; simp [eq_comm]
      rw [hfilter_eq]
      have hcard_ne : (Fintype.card (Sample n m ℓ S Finset.univ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcard_top : (Fintype.card (Sample n m ℓ S Finset.univ) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      have hS_ne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
      have hS_top : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hbij' :
          ((Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ targetM ω = a).card : ℝ≥0∞) *
              (S.card : ℝ≥0∞) =
            (Fintype.card (Sample n m ℓ S Finset.univ) : ℝ≥0∞) := by
        exact_mod_cast hbij
      rw [← hbij', ENNReal.mul_inv (Or.inr hS_top) (Or.inr hS_ne)]
      have hfil_ne :
          ((Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ targetM ω =
            a).card : ℝ≥0∞) ≠ 0 :=
        fun h0 ↦ by rw [h0, zero_mul] at hbij'; exact hcard_ne hbij'.symm
      have hfil_top :
          ((Finset.univ.filter fun ω : Sample n m ℓ S Finset.univ ↦ targetM ω =
            a).card : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      rw [← mul_assoc, ENNReal.mul_inv_cancel hfil_ne hfil_top, one_mul]
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun ω _ ↦
        ite_eq_right (fun hEq : a = targetM ω ↦ ha (hEq ▸ (targetMS ω).2))
  have hmi_eq :
      mutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω)) =
        Real.logb 2 S.card - condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) := by
    rw [mutualInformation_eq_entropy_sub_condEntropy, PMF.map_comp]
    change entropy (ν.map targetM) - condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) = _
    rw [htargetM_unif, entropy_uniformOfFinset]
  rw [hmi_eq]
  have hgen := expect_klDivBits_targetM_given_zAlice_le hℓ_pos hℓ_lt hS hG P
  have hGcard : ((Finset.univ : Finset (Fin m → S)).card : ℝ) = (S.card ^ m : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe]
    norm_cast
  have hratio : Real.logb 2 ((S.card ^ m : ℝ) / (Finset.univ : Finset (Fin m → S)).card) = 0 := by
    rw [hGcard, div_self (pow_ne_zero m (by exact_mod_cast hS.card_pos.ne')), Real.logb_one]
  rw [hratio, zero_div, zero_add] at hgen
  have hcard_msg : Real.logb 2 (Fintype.card (FixedPath s t)) =
      (t : ℝ) * Real.logb 2 s + (t : ℝ) + 1 := by
    rw [FullDecisionTree.card_fixedPath]
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    push_cast
    rw [Real.logb_mul (pow_ne_zero t (by positivity)) (by norm_num),
      Real.logb_pow, Real.logb_mul (by norm_num) hs_pos.ne', Real.logb_self_eq_one (by norm_num)]
    ring
  rw [hcard_msg] at hgen
  have hlog_s_ge : (2 : ℝ) ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < s))]
    norm_num; exact_mod_cast hs
  have ht_ge : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hden_pos : (0 : ℝ) < (m - ℓ : ℝ) := by
    have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
    linarith
  have hfrac_le : (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 1 / 99 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have : 100 * (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓ_bound
    linarith
  have hmsg_pos : 0 ≤ (t : ℝ) * Real.logb 2 s + (t : ℝ) + 1 := by positivity
  have h1 : (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * ((t : ℝ) * Real.logb 2 s + (t : ℝ) + 1) ≤
      (1 + 1 / 99) * ((t : ℝ) * Real.logb 2 s + (t : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hmsg_pos
  have h2 : (t : ℝ) + 1 ≤ (3 / 4 : ℝ) * ((t : ℝ) * Real.logb 2 s) := by nlinarith
  nlinarith


end Process

end Papers.arxiv_2509_02730
