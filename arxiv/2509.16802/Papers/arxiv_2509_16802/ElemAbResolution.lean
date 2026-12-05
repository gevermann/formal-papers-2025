module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.TensorResolution
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finsupp.Antidiagonal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Elementary Abelian Resolution `P_*(C_p)^{\otimes ν}` and Diagonal Evaluation Formulas

Constructs `elemAbRes p ν` by recursion on `ν`, defines the multi-index basis `elemAbBasis p ν d`,
proves the explicit degree-1 and degree-2 boundary formulas (`elemAbRes_bdryGen_single_one`,
`elemAbRes_bdryGen_single_two`), and proves the `G`-invariant diagonal evaluation formulas
(`elemAb_diag_eval_two`, `elemAb_diag_eval_even`) identifying the cup product with polynomial
multiplication.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 5. Elementary Abelian Resolution `elemAbRes p ν` and Multi-Index Basis -/

/-- Additive equivalence `(Fin ν → ZMod p) × ZMod p ≃+ (Fin (ν + 1) → ZMod p)` via `Fin.snoc`. -/
def finSnocAddEquiv (p ν : ℕ) : (Fin ν → ZMod p) × ZMod p ≃+ (Fin (ν + 1) → ZMod p) where
  toFun x := Fin.snoc x.1 x.2
  invFun v := (fun i ↦ v i.castSucc, v (Fin.last ν))
  left_inv x := by
    rcases x with ⟨v, a⟩
    apply Prod.ext
    · funext i; simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv v := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]

/-- Free `ZMod p [Fin ν → ZMod p]`-resolution `P_*(C_p)^{\otimes ν}` built recursively on `ν`. -/
noncomputable def elemAbRes (p : ℕ) [Fact p.Prime] :
    ∀ (ν : ℕ), FreeGComplex (Fin ν → ZMod p) (ZMod p)
  | 0 => trivRes p
  | ν + 1 => transportRes (finSnocAddEquiv p ν) (tensorRes (elemAbRes p ν) (cyclicRes p))

/-- Multi-index basis element of `(elemAbRes p ν).Basis n` for `d : Fin ν → ℕ`
with `∑ r, d r = n`. -/
noncomputable def elemAbBasis (p : ℕ) [Fact p.Prime] :
    ∀ (ν : ℕ) {n : ℕ} (d : Fin ν → ℕ), (∑ r : Fin ν, d r = n) → (elemAbRes p ν).Basis n
  | 0, 0, _, _ => ()
  | 0, _ + 1, _, h => absurd h (by simp)
  | ν + 1, _, d, h =>
    ⟨∑ r : Fin ν, d r.castSucc, d (Fin.last ν), by rw [← Fin.sum_univ_castSucc]; exact h,
      elemAbBasis p ν (fun r ↦ d r.castSucc) rfl, ()⟩

private theorem elemAbRes_succ_bdryGen_zero_left (p : ℕ) [Fact p.Prime] (ν n : ℕ)
    (a : (elemAbRes p ν).Basis 0) :
    (elemAbRes p (ν + 1)).bdryGen
      (⟨0, n + 1, zero_add _, a, ()⟩ :
        TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) (n + 1)) =
    (tensorChain (BB := fun _ ↦ Unit) (zero_add n)
      (Finsupp.single ((0 : Fin ν → ZMod p), a) (1 : ZMod p))
      (cyclicBdryGen p n ())).mapDomain (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) := by
  change (0 + (-1 : ZMod p) ^ 0 • tensorChain (BB := fun _ ↦ Unit) (zero_add n)
    (Finsupp.single ((0 : Fin ν → ZMod p), a) (1 : ZMod p))
    (cyclicBdryGen p n ())).mapDomain (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) = _
  rw [zero_add, pow_zero, one_smul]

private theorem elemAbRes_succ_bdryGen_zero_right (p : ℕ) [Fact p.Prime] (ν n : ℕ)
    (a : (elemAbRes p ν).Basis (n + 1)) :
    (elemAbRes p (ν + 1)).bdryGen
      (⟨n + 1, 0, add_zero _, a, ()⟩ :
        TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) (n + 1)) =
    (tensorChain (BB := fun _ ↦ Unit) (add_zero n)
      ((elemAbRes p ν).bdryGen a)
      (Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p))).mapDomain
      (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) := by
  change (tensorChain (BB := fun _ ↦ Unit) (add_zero n)
    ((elemAbRes p ν).bdryGen a)
    (Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) + 0).mapDomain
    (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) = _
  rw [add_zero]

/-- `elemAbBasis` at the zero multi-index equals `b0`. -/
theorem elemAbBasis_zero (p : ℕ) [Fact p.Prime] :
    ∀ (ν : ℕ), elemAbBasis p ν (fun _ ↦ 0) (by simp) = (elemAbRes p ν).b0
  | 0 => rfl
  | ν + 1 => by
    change (⟨∑ _ : Fin ν, 0, 0, _, elemAbBasis p ν (fun _ ↦ 0) rfl, ()⟩ :
      TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) 0) =
      ⟨0, 0, rfl, (elemAbRes p ν).b0, ()⟩
    have h0 : (∑ _ : Fin ν, (0 : ℕ)) = 0 := by simp
    have hb := elemAbBasis_zero p ν
    refine TensorBasis.ext h0 rfl ?_ HEq.rfl
    have h1 : ∀ (m : ℕ) (hm : m = 0) (h : ∑ _ : Fin ν, (0 : ℕ) = m),
        HEq (elemAbBasis p ν (fun _ ↦ 0) h) (elemAbBasis p ν (fun _ ↦ 0) h0) := by
      intro m hm h; subst hm; rfl
    exact (h1 _ h0 rfl).trans (heq_of_eq hb)

/-- Boundary of the coordinate degree-1 generator `e_r` in `elemAbRes p ν`. -/
theorem elemAbRes_bdryGen_single_one (p : ℕ) [Fact p.Prime] :
    ∀ (ν : ℕ) (r : Fin ν),
      (elemAbRes p ν).bdryGen
        (elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp)) =
      Finsupp.single (Pi.single r 1, (elemAbRes p ν).b0) 1 -
        Finsupp.single (0, (elemAbRes p ν).b0) 1
  | 0, r => Fin.elim0 r
  | ν + 1, r => by
    classical
    refine Fin.lastCases ?_ ?_ r
    · -- `r = Fin.last ν`: lives in the right factor `cyclicRes p`.
      have hzero_fun : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 1 i.castSucc) =
          fun _ ↦ 0 := by
        funext i; simp [Fin.castSucc_ne_last]
      have hsum0 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 1 i.castSucc) = 0 := by
        simp
      have hlast1 : Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 1 (Fin.last ν) = 1 := by simp
      have htb : elemAbBasis p (ν + 1) (n := 1) (Pi.single (Fin.last ν) 1) (by simp) =
          (⟨0, 1, zero_add _, (elemAbRes p ν).b0, ()⟩ :
            TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) 1) := by
        refine TensorBasis.ext hsum0 hlast1 ?_ HEq.rfl
        have hb := elemAbBasis_zero p ν
        have h1 : ∀ (d : Fin ν → ℕ) (hd : d = fun _ ↦ 0) (m : ℕ) (hm : m = 0)
            (h : ∑ i, d i = m), HEq (elemAbBasis p ν d h) ((elemAbRes p ν).b0) := by
          intro d hd m hm h; subst hd; subst hm; exact heq_of_eq hb
        exact h1 _ hzero_fun _ hsum0 rfl
      rw [htb, elemAbRes_succ_bdryGen_zero_left p ν 0 (elemAbRes p ν).b0,
        cyclicBdryGen_even p (by decide : 0 % 2 = 0), sub_eq_add_neg, tensorChain_add_right]
      have hneg : tensorChain (BB := fun _ ↦ Unit) (zero_add 0)
          (Finsupp.single ((0 : Fin ν → ZMod p), (elemAbRes p ν).b0) (1 : ZMod p))
          (-Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) =
          -Finsupp.single (((0 : Fin ν → ZMod p), (0 : ZMod p)),
            ⟨0, 0, rfl, (elemAbRes p ν).b0, ()⟩) 1 := by
        rw [← Finsupp.single_neg, tensorChain_single, mul_neg, mul_one, Finsupp.single_neg]
      rw [tensorChain_single, mul_one, hneg, Finsupp.mapDomain_add,
        ← Finsupp.single_neg, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.single_neg, ← sub_eq_add_neg]
      have hs1 : finSnocAddEquiv p ν (0, (1 : ZMod p)) = Pi.single (Fin.last ν) 1 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSnocAddEquiv, Fin.snoc_last]
        · intro j; simp [finSnocAddEquiv, Fin.snoc_castSucc, Fin.castSucc_ne_last]
      have hs0 : finSnocAddEquiv p ν (0, (0 : ZMod p)) = 0 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSnocAddEquiv, Fin.snoc_last]
        · intro j; simp [finSnocAddEquiv, Fin.snoc_castSucc]
      rw [hs1, hs0]
      rfl
    · intro j
      -- `r = j.castSucc`: lives in the left factor `elemAbRes p ν`.
      have hfun : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) j.castSucc 1 i.castSucc) =
          Pi.single j 1 := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
          simp [h, h']
      have hsum1 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) j.castSucc 1 i.castSucc) = 1 := by
        rw [hfun]; simp
      have hlast0 : Pi.single (M := fun _ ↦ ℕ) j.castSucc 1 (Fin.last ν) = 0 := by
        simp [(Fin.castSucc_ne_last j).symm]
      have htb : elemAbBasis p (ν + 1) (n := 1) (Pi.single j.castSucc 1) (by simp) =
          (⟨1, 0, add_zero _, elemAbBasis p ν (n := 1) (Pi.single j 1) (by simp), ()⟩ :
            TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) 1) := by
        refine TensorBasis.ext hsum1 hlast0 ?_ HEq.rfl
        have h1 : ∀ (d₁ d₂ : Fin ν → ℕ) (hd : d₁ = d₂) (m : ℕ) (hm : m = 1)
            (h1 : ∑ i, d₁ i = m) (h2 : ∑ i, d₂ i = 1),
            HEq (elemAbBasis p ν d₁ h1) (elemAbBasis p ν d₂ h2) := by
          intro d₁ d₂ hd m hm h1 h2; subst hd; subst hm; rfl
        exact h1 _ _ hfun _ hsum1 rfl (by simp)
      rw [htb, elemAbRes_succ_bdryGen_zero_right p ν 0 _,
        elemAbRes_bdryGen_single_one p ν j, sub_eq_add_neg, tensorChain_add_left]
      have hneg : tensorChain (BB := fun _ ↦ Unit) (add_zero 0)
          (-Finsupp.single ((0 : Fin ν → ZMod p), (elemAbRes p ν).b0) (1 : ZMod p))
          (Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) =
          -Finsupp.single (((0 : Fin ν → ZMod p), (0 : ZMod p)),
            ⟨0, 0, rfl, (elemAbRes p ν).b0, ()⟩) 1 := by
        rw [← Finsupp.single_neg, tensorChain_single, neg_mul, one_mul, Finsupp.single_neg]
      rw [tensorChain_single, mul_one, hneg, Finsupp.mapDomain_add,
        ← Finsupp.single_neg, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.single_neg, ← sub_eq_add_neg]
      have hs1 : finSnocAddEquiv p ν (Pi.single j 1, (0 : ZMod p)) = Pi.single j.castSucc 1 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSnocAddEquiv, Fin.snoc_last, (Fin.castSucc_ne_last j).symm]
        · intro k
          simp only [finSnocAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hkj' : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective _ h)
            simp [hkj, hkj']
      have hs0 : finSnocAddEquiv p ν (0, (0 : ZMod p)) = 0 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSnocAddEquiv, Fin.snoc_last]
        · intro k; simp [finSnocAddEquiv, Fin.snoc_castSucc]
      rw [hs1, hs0]
      rfl

/-- Boundary of the coordinate degree-2 generator `e_r^{(2)}` in `elemAbRes p ν`. -/
theorem elemAbRes_bdryGen_single_two (p : ℕ) [Fact p.Prime] :
    ∀ (ν : ℕ) (r : Fin ν),
      (elemAbRes p ν).bdryGen
        (elemAbBasis p ν (n := 2) (Pi.single r 2) (by simp)) =
      ∑ a : ZMod p,
        Finsupp.single
          (Pi.single r a, elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp)) 1
  | 0, r => Fin.elim0 r
  | ν + 1, r => by
    classical
    refine Fin.lastCases ?_ ?_ r
    · have hzero_fun : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 2 i.castSucc) =
          fun _ ↦ 0 := by
        funext i; simp [Fin.castSucc_ne_last]
      have hsum0 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 2 i.castSucc) = 0 := by
        simp
      have hlast2 : Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 2 (Fin.last ν) = 2 := by simp
      have htb : elemAbBasis p (ν + 1) (n := 2) (Pi.single (Fin.last ν) 2) (by simp) =
          (⟨0, 2, zero_add _, (elemAbRes p ν).b0, ()⟩ :
            TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) 2) := by
        refine TensorBasis.ext hsum0 hlast2 ?_ HEq.rfl
        have hb := elemAbBasis_zero p ν
        have h1 : ∀ (d : Fin ν → ℕ) (hd : d = fun _ ↦ 0) (m : ℕ) (hm : m = 0)
            (h : ∑ i, d i = m), HEq (elemAbBasis p ν d h) ((elemAbRes p ν).b0) := by
          intro d hd m hm h; subst hd; subst hm; exact heq_of_eq hb
        exact h1 _ hzero_fun _ hsum0 rfl
      rw [htb, elemAbRes_succ_bdryGen_zero_left p ν 1 (elemAbRes p ν).b0,
        cyclicBdryGen_odd p (by decide : 1 % 2 ≠ 0)]
      have hsumT : ∀ (s : Finset (ZMod p)),
          (tensorChain (BB := fun _ ↦ Unit) (zero_add 1)
            (Finsupp.single ((0 : Fin ν → ZMod p), (elemAbRes p ν).b0) (1 : ZMod p))
            (∑ a ∈ s, Finsupp.single (a, ()) (1 : ZMod p))).mapDomain
              (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) =
          ∑ a ∈ s, Finsupp.single
            (Pi.single (Fin.last ν) a,
              elemAbBasis p (ν + 1) (n := 1) (Pi.single (Fin.last ν) 1) (by simp))
            (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, tensorChain_zero_right,
            Finsupp.mapDomain_zero]; rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, tensorChain_add_right, Finsupp.mapDomain_add,
            tensorChain_single, one_mul, Finsupp.mapDomain_single, ih, Finset.sum_insert ha]
          congr 1
          refine congrArg (fun x ↦ Finsupp.single x (1 : ZMod p)) (Prod.ext ?_ ?_)
          · funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [finSnocAddEquiv, Fin.snoc_last]
            · intro j; simp [finSnocAddEquiv, Fin.snoc_castSucc, Fin.castSucc_ne_last]
          · have hz1 : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 1 i.castSucc) =
                fun _ ↦ 0 := by
              funext i; simp [Fin.castSucc_ne_last]
            have hsum1 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) (Fin.last ν) 1 i.castSucc) = 0 :=
              by simp
            refine TensorBasis.ext hsum1.symm (by simp [elemAbBasis]) ?_ HEq.rfl
            have hb := elemAbBasis_zero p ν
            have h1 : ∀ (d : Fin ν → ℕ) (hd : d = fun _ ↦ 0) (m : ℕ) (hm : m = 0)
                (h : ∑ i, d i = m), HEq ((elemAbRes p ν).b0) (elemAbBasis p ν d h) := by
              intro d hd m hm h; subst hd; subst hm; exact heq_of_eq hb.symm
            exact h1 _ hz1 _ hsum1 rfl
      exact hsumT Finset.univ
    · intro j
      have hfun : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) j.castSucc 2 i.castSucc) =
          Pi.single j 2 := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
          simp [h, h']
      have hsum2 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) j.castSucc 2 i.castSucc) = 2 := by
        rw [hfun]; simp
      have hlast0 : Pi.single (M := fun _ ↦ ℕ) j.castSucc 2 (Fin.last ν) = 0 := by
        simp [(Fin.castSucc_ne_last j).symm]
      have htb : elemAbBasis p (ν + 1) (n := 2) (Pi.single j.castSucc 2) (by simp) =
          (⟨2, 0, add_zero _, elemAbBasis p ν (n := 2) (Pi.single j 2) (by simp), ()⟩ :
            TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) 2) := by
        refine TensorBasis.ext hsum2 hlast0 ?_ HEq.rfl
        have h1 : ∀ (d₁ d₂ : Fin ν → ℕ) (hd : d₁ = d₂) (m : ℕ) (hm : m = 2)
            (h1 : ∑ i, d₁ i = m) (h2 : ∑ i, d₂ i = 2),
            HEq (elemAbBasis p ν d₁ h1) (elemAbBasis p ν d₂ h2) := by
          intro d₁ d₂ hd m hm h1 h2; subst hd; subst hm; rfl
        exact h1 _ _ hfun _ hsum2 rfl (by simp)
      rw [htb, elemAbRes_succ_bdryGen_zero_right p ν 1 _,
        elemAbRes_bdryGen_single_two p ν j]
      have hsumT : ∀ (s : Finset (ZMod p)),
          (tensorChain (BB := fun _ ↦ Unit) (add_zero 1)
            (∑ a ∈ s, Finsupp.single (Pi.single j a,
              elemAbBasis p ν (n := 1) (Pi.single j 1) (by simp)) (1 : ZMod p))
            (Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p))).mapDomain
              (fun x ↦ (finSnocAddEquiv p ν x.1, x.2)) =
          ∑ a ∈ s, Finsupp.single
            (Pi.single j.castSucc a,
              elemAbBasis p (ν + 1) (n := 1) (Pi.single j.castSucc 1) (by simp))
            (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, tensorChain_zero_left,
            Finsupp.mapDomain_zero]; rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, tensorChain_add_left, Finsupp.mapDomain_add,
            tensorChain_single, mul_one, Finsupp.mapDomain_single, ih, Finset.sum_insert ha]
          congr 1
          refine congrArg (fun x ↦ Finsupp.single x (1 : ZMod p)) (Prod.ext ?_ ?_)
          · funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [finSnocAddEquiv, Fin.snoc_last, (Fin.castSucc_ne_last j).symm]
            · intro k
              simp only [finSnocAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.snoc_castSucc]
              by_cases hkj : k = j
              · subst hkj; simp
              · have hkj' : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective _ h)
                simp [hkj, hkj']
          · have hfun1 : (fun i : Fin ν ↦ Pi.single (M := fun _ ↦ ℕ) j.castSucc 1 i.castSucc) =
                Pi.single j 1 := by
              funext i
              by_cases h : i = j
              · subst h; simp
              · have h' : i.castSucc ≠ j.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
                simp [h, h']
            have hsum1 : (∑ i : Fin ν, Pi.single (M := fun _ ↦ ℕ) j.castSucc 1 i.castSucc) = 1 := by
              rw [hfun1]; simp
            refine TensorBasis.ext hsum1.symm
              (by simp [elemAbBasis, (Fin.castSucc_ne_last j).symm]) ?_ HEq.rfl
            have h1 : ∀ (d₁ d₂ : Fin ν → ℕ) (hd : d₁ = d₂) (m : ℕ) (hm : m = 1)
                (h1 : ∑ i, d₁ i = 1) (h2 : ∑ i, d₂ i = m),
                HEq (elemAbBasis p ν d₁ h1) (elemAbBasis p ν d₂ h2) := by
              intro d₁ d₂ hd m hm h1 h2; subst hd; subst hm; rfl
            exact h1 _ _ hfun1.symm _ hsum1 (by simp) rfl
      exact hsumT Finset.univ

/-! ### 6. Diagonal Evaluation Formulas (`p = 2` and Odd Prime `p`) -/

private theorem basis_pair_congr {B : ℕ → Type} {R : Type}
    (F : ∀ {u v : ℕ}, B u → B v → R)
    {u₁ u₂ v₁ v₂ : ℕ} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {a₁ : B u₁} {a₂ : B u₂} {b₁ : B v₁} {b₂ : B v₂}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) : F a₁ b₁ = F a₂ b₂ := by
  subst hu; subst hv; cases ha; cases hb; rfl

private theorem elemAbBasis_heq (p : ℕ) [Fact p.Prime] {ν : ℕ}
    {d₁ d₂ : Fin ν → ℕ} (hd : d₁ = d₂) {n₁ n₂ : ℕ}
    (h₁ : ∑ r, d₁ r = n₁) (h₂ : ∑ r, d₂ r = n₂) :
    HEq (elemAbBasis p ν d₁ h₁) (elemAbBasis p ν d₂ h₂) := by
  subst hd
  have hn : n₁ = n₂ := h₁.symm.trans h₂
  subst hn
  rfl

private theorem mapDomain_pair_sum {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {B : ℕ → Type} {R : Type} [CommRing R] (e : G₁ ≃+ G₂) {n : ℕ}
    (z : FreePairElem G₁ B n →₀ R) (F : ∀ {u v : ℕ}, B u → B v → R) :
    (z.mapDomain (fun x ↦ (⟨x.p, x.q, x.hpq, e x.g₁, x.b₁, e x.g₂, x.b₂⟩ :
      FreePairElem G₂ B n))).sum (fun x r ↦ r * F x.b₁ x.b₂) =
      z.sum (fun x r ↦ r * F x.b₁ x.b₂) := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro z₁ z₂ h₁ h₂
    rw [Finsupp.mapDomain_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), h₁, h₂]
  · intro x r
    rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]

private theorem tensorPairChain_eval_sum {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R)
    (F : ∀ {u v : ℕ}, TensorBasis BA BB u → TensorBasis BA BB v → R) :
    (tensorPairChain hpq z₁ z₂).sum (fun x r ↦ r * F x.b₁ x.b₂) =
      z₁.sum fun x r₁ ↦ r₁ *
        z₂.sum fun y r₂ ↦ ((-1 : R) ^ (x.q * y.p) * r₂) *
          F ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩ ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩ := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · simp [tensorPairChain_zero_left]
  · intro u v hu hv
    rw [tensorPairChain_add_left,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), hu, hv]
  · intro x r₁
    rw [Finsupp.sum_single_index (zero_mul _)]
    refine Finsupp.induction_linear z₂ ?_ ?_ ?_
    · simp [tensorPairChain_zero_right]
    · intro u v hu hv
      rw [tensorPairChain_add_right,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
        mul_add, hu, hv]
    · intro y r₂
      rw [tensorPairChain_single, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (by simp)]
      ring

private theorem sum_finsupp_mul {ι α R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → α →₀ R) (h : α → R) :
    (∑ i ∈ s, f i).sum (fun x r ↦ r * h x) = ∑ i ∈ s, (f i).sum (fun x r ↦ r * h x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      ih, Finset.sum_insert ha]

private theorem sum_finsupp_weighted {ι α R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → α →₀ R) (w h : α → R) :
    (∑ i ∈ s, f i).sum (fun x r ↦ (w x * r) * h x) =
      ∑ i ∈ s, (f i).sum (fun x r ↦ (w x * r) * h x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
      ih, Finset.sum_insert ha]

private theorem sum_antidiagonal_nat_eq_fin {R : Type*} [AddCommMonoid R] (k : ℕ)
    (G : ℕ → ℕ → R) :
    (∑ z ∈ Finset.antidiagonal k, G z.1 z.2) =
      ∑ i : Fin (k + 1), G i.val (k - i.val) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ (i.val, k - i.val)) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_antidiagonal]
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg Prod.fst h)
  · intro z hz
    rw [Finset.mem_antidiagonal] at hz
    exact ⟨⟨z.1, by omega⟩, Finset.mem_univ _, Prod.ext rfl (by dsimp; omega)⟩
  · intro _ _; rfl

private theorem sum_antidiagonal_fin_succ {ν : ℕ} {R : Type*} [AddCommMonoid R]
    (d : Fin (ν + 1) →₀ ℕ) (f : (Fin (ν + 1) →₀ ℕ) → (Fin (ν + 1) →₀ ℕ) → R) :
    (∑ x ∈ Finset.antidiagonal d, f x.1 x.2) =
      ∑ y ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm (fun r : Fin ν ↦ d r.castSucc)),
        ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
          f (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.1 r) z.1))
            (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.2 r) z.2)) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun yz _ ↦
      (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ yz.1.1 r) yz.2.1),
       Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ yz.1.2 r) yz.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ hyz
    rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hyz
    rw [Finset.mem_antidiagonal]
    ext i
    simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hyz.2
    · intro r
      have hr := Finsupp.ext_iff.mp hyz.1 r
      simpa [Fin.snoc_castSucc] using hr
  · rintro ⟨⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ _ ⟨⟨y₁', y₂'⟩, ⟨z₁', z₂'⟩⟩ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · ext r
      have hr := Finsupp.ext_iff.mp h1 r.castSucc
      simpa [Fin.snoc_castSucc] using hr
    · ext r
      have hr := Finsupp.ext_iff.mp h2 r.castSucc
      simpa [Fin.snoc_castSucc] using hr
    · have hl := Finsupp.ext_iff.mp h1 (Fin.last ν)
      simpa [Fin.snoc_last] using hl
    · have hl := Finsupp.ext_iff.mp h2 (Fin.last ν)
      simpa [Fin.snoc_last] using hl
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    refine ⟨((Finsupp.equivFunOnFinite.symm (fun r ↦ a r.castSucc),
              Finsupp.equivFunOnFinite.symm (fun r ↦ b r.castSucc)),
             (a (Fin.last ν), b (Fin.last ν))), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · ext r
        have hr := Finsupp.ext_iff.mp hab r.castSucc
        simpa using hr
      · have hl := Finsupp.ext_iff.mp hab (Fin.last ν)
        simpa using hl
    · refine Prod.ext ?_ ?_ <;>
      · ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro r; simp [Fin.snoc_castSucc]
  · intro _ _; rfl

private theorem zmod_two_lt_sum_eq_one :
    (∑ a : ZMod 2, ∑ b : ZMod 2, if a.val < b.val then (1 : ZMod 2) else 0) = 1 := by
  decide

private theorem zmod_odd_lt_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then (1 : ZMod p) else 0) = 0 := by
  classical
  let S : ZMod p := ∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then (1 : ZMod p) else 0
  have hsymm : (∑ a : ZMod p, ∑ b : ZMod p, if b.val < a.val then (1 : ZMod p) else 0) = S := by
    rw [Finset.sum_comm]
  have htri : ∀ a b : ZMod p,
      (if a.val < b.val then (1 : ZMod p) else 0) + (if b.val < a.val then 1 else 0) +
        (if a = b then 1 else 0) = 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun h ↦ hab (ZMod.val_injective p h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hab, hlt, Nat.not_lt.mpr (le_of_lt hlt)]
      · simp [hab, hgt, Nat.not_lt.mpr (le_of_lt hgt)]
  have hsum : S + S + (∑ a : ZMod p, ∑ b : ZMod p, if a = b then (1 : ZMod p) else 0) =
      ∑ a : ZMod p, ∑ b : ZMod p, (1 : ZMod p) := by
    calc S + S + (∑ a : ZMod p, ∑ b : ZMod p, if a = b then (1 : ZMod p) else 0)
        = (∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then (1 : ZMod p) else 0) +
          (∑ a : ZMod p, ∑ b : ZMod p, if b.val < a.val then (1 : ZMod p) else 0) +
          (∑ a : ZMod p, ∑ b : ZMod p, if a = b then (1 : ZMod p) else 0) := by
            rw [hsymm]
      _ = ∑ a : ZMod p, ∑ b : ZMod p,
            ((if a.val < b.val then (1 : ZMod p) else 0) + (if b.val < a.val then 1 else 0) +
              (if a = b then 1 else 0)) := by
            simp only [← Finset.sum_add_distrib]
      _ = ∑ a : ZMod p, ∑ b : ZMod p, (1 : ZMod p) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ htri a b
  have hdiag : (∑ a : ZMod p, ∑ b : ZMod p, if a = b then (1 : ZMod p) else 0) = 0 := by
    simp [ZMod.card]
  have htot : (∑ a : ZMod p, ∑ b : ZMod p, (1 : ZMod p)) = 0 := by
    simp [ZMod.card]
  have h2S : (2 : ZMod p) * S = 0 := by
    rw [hdiag, htot, add_zero] at hsum
    simpa [two_mul] using hsum
  have hcast : ((2 * S.val : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h2S]
  have hdvd : p ∣ 2 * S.val := (ZMod.natCast_eq_zero_iff (2 * S.val) p).mp hcast
  have hndvd2 : ¬ p ∣ 2 := by
    intro h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hdvdS : p ∣ S.val := ((Fact.out : p.Prime).dvd_mul.mp hdvd).resolve_left hndvd2
  have hSval : S.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvdS S.val_lt
  exact (ZMod.val_eq_zero S).mp hSval

private theorem cyclicDiagGen_eval_two (k : ℕ) (G : ℕ → ℕ → ZMod 2) :
    (cyclicDiagGen 2 k ()).sum (fun y r ↦ r * G y.p y.q) =
      ∑ z ∈ Finset.antidiagonal k, G z.1 z.2 := by
  classical
  rw [sum_antidiagonal_nat_eq_fin]
  by_cases hk : k % 2 = 0
  · rw [cyclicDiagGen_even 2 hk,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_finsupp_mul, sum_finsupp_mul]
    have h1 : (∑ i : Fin (k / 2 + 1),
        (Finsupp.single (⟨2 * i.val, 2 * (k / 2 - i.val), by omega, 0, (), 0, ()⟩ :
          FreePairElem (ZMod 2) (fun _ ↦ Unit) k) (1 : ZMod 2)).sum (fun y r ↦ r * G y.p y.q)) =
        ∑ i : Fin (k / 2 + 1), G (2 * i.val) (k - 2 * i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_single_index (zero_mul _), one_mul]
      dsimp only; congr 1; omega
    have h2 : (∑ i : Fin (k / 2),
        (∑ a : ZMod 2, ∑ b : ZMod 2, if a.val < b.val then
          Finsupp.single (⟨2 * i.val + 1, 2 * (k / 2 - 1 - i.val) + 1, by omega, a, (), b, ()⟩ :
            FreePairElem (ZMod 2) (fun _ ↦ Unit) k) (1 : ZMod 2) else 0).sum
          (fun y r ↦ r * G y.p y.q)) =
        ∑ i : Fin (k / 2), G (2 * i.val + 1) (k - (2 * i.val + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_finsupp_mul]
      have hinner : ∀ a : ZMod 2,
          (∑ b : ZMod 2, if a.val < b.val then
            Finsupp.single (⟨2 * i.val + 1, 2 * (k / 2 - 1 - i.val) + 1, by omega, a, (), b, ()⟩ :
              FreePairElem (ZMod 2) (fun _ ↦ Unit) k) (1 : ZMod 2) else 0).sum
            (fun y r ↦ r * G y.p y.q) =
          (∑ b : ZMod 2, if a.val < b.val then (1 : ZMod 2) else 0) *
            G (2 * i.val + 1) (k - (2 * i.val + 1)) := by
        intro a
        rw [sum_finsupp_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hlt : a.val < b.val
        · rw [ite_eq_left hlt, ite_eq_left hlt, Finsupp.sum_single_index (zero_mul _)]
          dsimp only; congr 2; omega
        · rw [ite_eq_right hlt, ite_eq_right hlt, Finsupp.sum_zero_index, zero_mul]
      simp_rw [hinner, ← Finset.sum_mul, zmod_two_lt_sum_eq_one, one_mul]
    rw [h1, h2]
    have hsplit : (∑ i : Fin (k + 1), G i.val (k - i.val)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val % 2 = 0), G i.val (k - i.val)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val % 2 ≠ 0), G i.val (k - i.val)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 1) ↦ i.val % 2 = 0)]
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun i _ ↦ (⟨2 * i.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    · refine Finset.sum_bij (fun i _ ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
  · rw [cyclicDiagGen_odd 2 hk, sum_finsupp_mul]
    have hterm : ∀ i : Fin (k / 2 + 1),
        (Finsupp.single (⟨2 * i.val, 2 * (k / 2 - i.val) + 1, by omega, 0, (), 0, ()⟩ :
            FreePairElem (ZMod 2) (fun _ ↦ Unit) k) (1 : ZMod 2) +
          Finsupp.single (⟨2 * i.val + 1, 2 * (k / 2 - i.val), by omega, 0, (), 1, ()⟩ :
            FreePairElem (ZMod 2) (fun _ ↦ Unit) k) (1 : ZMod 2)).sum
          (fun y r ↦ r * G y.p y.q) =
        G (2 * i.val) (k - 2 * i.val) + G (2 * i.val + 1) (k - (2 * i.val + 1)) := by
      intro i
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
        one_mul, one_mul]
      dsimp only
      congr 1 <;> congr 1 <;> omega
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsplit : (∑ i : Fin (k + 1), G i.val (k - i.val)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val % 2 = 0), G i.val (k - i.val)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val % 2 ≠ 0), G i.val (k - i.val)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 1) ↦ i.val % 2 = 0)]
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun i _ ↦ (⟨2 * i.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    · refine Finset.sum_bij (fun i _ ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl

private theorem cyclicDiagGen_eval_even {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k q : ℕ)
    (G : ℕ → ℕ → ZMod p) :
    (cyclicDiagGen p (2 * k) ()).sum (fun y r ↦ ((-1 : ZMod p) ^ (q * y.p) * r) * G y.p y.q) =
      ∑ z ∈ Finset.antidiagonal k, G (2 * z.1) (2 * z.2) := by
  classical
  rw [sum_antidiagonal_nat_eq_fin k (fun a b ↦ G (2 * a) (2 * b)),
    cyclicDiagGen_even p (by omega : (2 * k) % 2 = 0),
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
    sum_finsupp_weighted, sum_finsupp_weighted]
  have h1 : (∑ i : Fin (2 * k / 2 + 1),
      (Finsupp.single (⟨2 * i.val, 2 * (2 * k / 2 - i.val), by omega, 0, (), 0, ()⟩ :
        FreePairElem (ZMod p) (fun _ ↦ Unit) (2 * k)) (1 : ZMod p)).sum
        (fun y r ↦ ((-1 : ZMod p) ^ (q * y.p) * r) * G y.p y.q)) =
      ∑ i : Fin (k + 1), G (2 * i.val) (2 * (k - i.val)) := by
    have hk2 : 2 * k / 2 = k := by omega
    refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin (k + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
    intro i _
    rw [Finsupp.sum_single_index (by simp)]
    have hsgn : (-1 : ZMod p) ^ (q * (2 * i.val)) = 1 := by
      rw [show q * (2 * i.val) = 2 * (q * i.val) by ring, pow_mul]; simp
    simp [hsgn, hk2]
  have h2 : (∑ i : Fin (2 * k / 2),
      (∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then
        Finsupp.single (⟨2 * i.val + 1, 2 * (2 * k / 2 - 1 - i.val) + 1, by omega, a, (), b, ()⟩ :
          FreePairElem (ZMod p) (fun _ ↦ Unit) (2 * k)) (1 : ZMod p) else 0).sum
        (fun y r ↦ ((-1 : ZMod p) ^ (q * y.p) * r) * G y.p y.q)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [sum_finsupp_weighted]
    have hinner : ∀ a : ZMod p,
        (∑ b : ZMod p, if a.val < b.val then
          Finsupp.single (⟨2 * i.val + 1, 2 * (2 * k / 2 - 1 - i.val) + 1, by omega,
            a, (), b, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) (2 * k)) (1 : ZMod p) else 0).sum
          (fun y r ↦ ((-1 : ZMod p) ^ (q * y.p) * r) * G y.p y.q) =
        (∑ b : ZMod p, if a.val < b.val then (1 : ZMod p) else 0) *
          ((-1 : ZMod p) ^ (q * (2 * i.val + 1)) *
            G (2 * i.val + 1) (2 * (2 * k / 2 - 1 - i.val) + 1)) := by
      intro a
      rw [sum_finsupp_weighted, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hlt : a.val < b.val
      · rw [ite_eq_left hlt, ite_eq_left hlt, Finsupp.sum_single_index (by simp)]
        ring
      · rw [ite_eq_right hlt, ite_eq_right hlt, Finsupp.sum_zero_index, zero_mul]
    simp_rw [hinner, ← Finset.sum_mul, zmod_odd_lt_sum_eq_zero hp, zero_mul]
  rw [h1, h2, add_zero]

private theorem elemAbRes_succ_diagGen_sum (p : ℕ) [Fact p.Prime] (ν n : ℕ)
    (t : (elemAbRes p (ν + 1)).Basis n)
    (F : ∀ {u v : ℕ}, (elemAbRes p (ν + 1)).Basis u → (elemAbRes p (ν + 1)).Basis v → ZMod p) :
    ((elemAbRes p (ν + 1)).diagGen t).sum (fun x r ↦ r * F x.b₁ x.b₂) =
      ((elemAbRes p ν).diagGen t.a).sum fun x r₁ ↦ r₁ *
        (cyclicDiagGen p t.q ()).sum fun y r₂ ↦ ((-1 : ZMod p) ^ (x.q * y.p) * r₂) *
          F ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩ ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩ := by
  let F' : ∀ {u v : ℕ}, TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) u →
      TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) v → ZMod p := F
  exact (mapDomain_pair_sum (finSnocAddEquiv p ν)
    (tensorPairChain (show t.p + t.q = n from t.hpq)
      ((elemAbRes p ν).diagGen t.a) (cyclicDiagGen p t.q ())) F').trans
    (tensorPairChain_eval_sum _ _ _ F')

private theorem elemAbBasis_snoc_heq (p : ℕ) [Fact p.Prime] {ν : ℕ}
    (a : Fin ν → ℕ) (k : ℕ) {d : Fin (ν + 1) → ℕ}
    (hd : d = Fin.snoc a k) {n : ℕ} (h : ∑ r : Fin (ν + 1), d r = n) :
    HEq (⟨∑ r : Fin ν, a r, k, rfl, elemAbBasis p ν a rfl, ()⟩ :
          (elemAbRes p (ν + 1)).Basis ((∑ r : Fin ν, a r) + k))
        (elemAbBasis p (ν + 1) d h) := by
  subst hd
  have hn : (∑ r : Fin ν, a r) + k = n := by
    rw [← h, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  subst hn
  refine heq_of_eq (TensorBasis.ext ?_ ?_ ?_ HEq.rfl)
  · simp [elemAbBasis, Fin.snoc_castSucc]
  · simp [elemAbBasis, Fin.snoc_last]
  · exact elemAbBasis_heq p (by funext r; simp [Fin.snoc_castSucc]) rfl rfl

/-- Diagonal evaluation formula for `p = 2`: summing any `G`-invariant pairing `F` over
`(elemAbRes 2 ν).diagGen (elemAbBasis 2 ν d hd)` yields the `Finset.antidiagonal d` convolution. -/
theorem elemAb_diag_eval_two :
    ∀ (ν : ℕ) {n : ℕ} (d : Fin ν →₀ ℕ) (hd : ∑ r : Fin ν, d r = n)
      (F : ∀ {u v : ℕ}, (elemAbRes 2 ν).Basis u → (elemAbRes 2 ν).Basis v → ZMod 2),
      ((elemAbRes 2 ν).diagGen (elemAbBasis 2 ν (fun r ↦ d r) hd)).sum
        (fun x r ↦ r * F x.b₁ x.b₂) =
      ∑ x ∈ Finset.antidiagonal d,
        F (elemAbBasis 2 ν (fun r ↦ x.1 r) rfl) (elemAbBasis 2 ν (fun r ↦ x.2 r) rfl)
  | 0, n, d, hd, F => by
    have hn : n = 0 := by simpa using hd.symm
    subst hn
    have hd0 : d = 0 := by ext i; exact Fin.elim0 i
    subst hd0
    change (Finsupp.single (⟨0, 0, rfl, 0, (), 0, ()⟩ :
      FreePairElem (Fin 0 → ZMod 2) (trivRes 2).Basis 0) (1 : ZMod 2)).sum
      (fun x r ↦ r * F x.b₁ x.b₂) = _
    rw [Finsupp.sum_single_index (zero_mul _), one_mul]
    have hanti : Finset.antidiagonal (0 : Fin 0 →₀ ℕ) = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro _; exact ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [hanti, Finset.sum_singleton]
    rfl
  | ν + 1, n, d, hd, F => by
    let dInit : Fin ν →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun r ↦ d r.castSucc)
    rw [elemAbRes_succ_diagGen_sum 2 ν n _ F]
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    simp_rw [hneg1, one_pow, one_mul]
    have hinner : ∀ (x : FreePairElem (Fin ν → ZMod 2) (elemAbRes 2 ν).Basis
        (∑ r : Fin ν, d r.castSucc)),
        (cyclicDiagGen 2 (d (Fin.last ν)) ()).sum
          (fun y r₂ ↦ r₂ * F ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩ ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩) =
        ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
          F ⟨x.p, z.1, rfl, x.b₁, ()⟩ ⟨x.q, z.2, rfl, x.b₂, ()⟩ := fun x ↦
      cyclicDiagGen_eval_two (d (Fin.last ν))
        (fun a b ↦ F ⟨x.p, a, rfl, x.b₁, ()⟩ ⟨x.q, b, rfl, x.b₂, ()⟩)
    conv_lhs => dsimp only [elemAbBasis]
    simp_rw [hinner]
    let F' : ∀ {u v : ℕ}, TensorBasis (elemAbRes 2 ν).Basis (fun _ ↦ Unit) u →
        TensorBasis (elemAbRes 2 ν).Basis (fun _ ↦ Unit) v → ZMod 2 := F
    have hIH := elemAb_diag_eval_two ν dInit rfl
      (fun {u v} a b ↦ ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
        F' ⟨u, z.1, rfl, a, ()⟩ ⟨v, z.2, rfl, b, ()⟩)
    trans (∑ y ∈ Finset.antidiagonal dInit, ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
      F' ⟨∑ r : Fin ν, y.1 r, z.1, rfl, elemAbBasis 2 ν (fun r ↦ y.1 r) rfl, ()⟩
        ⟨∑ r : Fin ν, y.2 r, z.2, rfl, elemAbBasis 2 ν (fun r ↦ y.2 r) rfl, ()⟩)
    · exact hIH
    · rw [sum_antidiagonal_fin_succ d (fun a b ↦
        F (elemAbBasis 2 (ν + 1) (fun r ↦ a r) rfl) (elemAbBasis 2 (ν + 1) (fun r ↦ b r) rfl))]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hsum1 : ∑ r : Fin (ν + 1),
          (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.1 r) z.1)) r =
          (∑ r : Fin ν, y.1 r) + z.1 := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum2 : ∑ r : Fin (ν + 1),
          (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.2 r) z.2)) r =
          (∑ r : Fin ν, y.2 r) + z.2 := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      refine basis_pair_congr (B := (elemAbRes 2 (ν + 1)).Basis) F hsum1.symm hsum2.symm ?_ ?_
      · exact elemAbBasis_snoc_heq 2 (fun r ↦ y.1 r) z.1 (by funext r; simp) rfl
      · exact elemAbBasis_snoc_heq 2 (fun r ↦ y.2 r) z.2 (by funext r; simp) rfl

/-- Diagonal evaluation formula for odd prime `p`: summing any `G`-invariant pairing `F` over
`(elemAbRes p ν).diagGen (elemAbBasis p ν (2 * d) hd)` kills all odd-degree cross terms and
yields the `Finset.antidiagonal d` convolution on even-degree generators. -/
theorem elemAb_diag_eval_even (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∀ (ν : ℕ) {n : ℕ} (d : Fin ν →₀ ℕ) (hd : ∑ r : Fin ν, 2 * d r = n)
      (F : ∀ {u v : ℕ}, (elemAbRes p ν).Basis u → (elemAbRes p ν).Basis v → ZMod p),
      ((elemAbRes p ν).diagGen (elemAbBasis p ν (fun r ↦ 2 * d r) hd)).sum
        (fun x r ↦ r * F x.b₁ x.b₂) =
      ∑ x ∈ Finset.antidiagonal d,
        F (elemAbBasis p ν (fun r ↦ 2 * x.1 r) rfl) (elemAbBasis p ν (fun r ↦ 2 * x.2 r) rfl)
  | 0, n, d, hd, F => by
    have hn : n = 0 := by simpa using hd.symm
    subst hn
    have hd0 : d = 0 := by ext i; exact Fin.elim0 i
    subst hd0
    change (Finsupp.single (⟨0, 0, rfl, 0, (), 0, ()⟩ :
      FreePairElem (Fin 0 → ZMod p) (trivRes p).Basis 0) (1 : ZMod p)).sum
      (fun x r ↦ r * F x.b₁ x.b₂) = _
    rw [Finsupp.sum_single_index (zero_mul _), one_mul]
    have hanti : Finset.antidiagonal (0 : Fin 0 →₀ ℕ) = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro _; exact ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [hanti, Finset.sum_singleton]
    rfl
  | ν + 1, n, d, hd, F => by
    let dInit : Fin ν →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun r ↦ d r.castSucc)
    rw [elemAbRes_succ_diagGen_sum p ν n _ F]
    have hinner : ∀ (x : FreePairElem (Fin ν → ZMod p) (elemAbRes p ν).Basis
        (∑ r : Fin ν, 2 * d r.castSucc)),
        (cyclicDiagGen p (2 * d (Fin.last ν)) ()).sum
          (fun y r₂ ↦ ((-1 : ZMod p) ^ (x.q * y.p) * r₂) *
            F ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩ ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩) =
        ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
          F ⟨x.p, 2 * z.1, rfl, x.b₁, ()⟩ ⟨x.q, 2 * z.2, rfl, x.b₂, ()⟩ := fun x ↦
      cyclicDiagGen_eval_even hp (d (Fin.last ν)) x.q
        (fun a b ↦ F ⟨x.p, a, rfl, x.b₁, ()⟩ ⟨x.q, b, rfl, x.b₂, ()⟩)
    conv_lhs => dsimp only [elemAbBasis]
    simp_rw [hinner]
    let F' : ∀ {u v : ℕ}, TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) u →
        TensorBasis (elemAbRes p ν).Basis (fun _ ↦ Unit) v → ZMod p := F
    have hIH := elemAb_diag_eval_even p hp ν dInit rfl
      (fun {u v} a b ↦ ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
        F' ⟨u, 2 * z.1, rfl, a, ()⟩ ⟨v, 2 * z.2, rfl, b, ()⟩)
    trans (∑ y ∈ Finset.antidiagonal dInit, ∑ z ∈ Finset.antidiagonal (d (Fin.last ν)),
      F' ⟨∑ r : Fin ν, 2 * y.1 r, 2 * z.1, rfl, elemAbBasis p ν (fun r ↦ 2 * y.1 r) rfl, ()⟩
        ⟨∑ r : Fin ν, 2 * y.2 r, 2 * z.2, rfl, elemAbBasis p ν (fun r ↦ 2 * y.2 r) rfl, ()⟩)
    · exact hIH
    · rw [sum_antidiagonal_fin_succ d (fun a b ↦
        F (elemAbBasis p (ν + 1) (fun r ↦ 2 * a r) rfl)
          (elemAbBasis p (ν + 1) (fun r ↦ 2 * b r) rfl))]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hsum1 : ∑ r : Fin (ν + 1),
          2 * (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.1 r) z.1)) r =
          (∑ r : Fin ν, 2 * y.1 r) + 2 * z.1 := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum2 : ∑ r : Fin (ν + 1),
          2 * (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun r ↦ y.2 r) z.2)) r =
          (∑ r : Fin ν, 2 * y.2 r) + 2 * z.2 := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      refine basis_pair_congr (B := (elemAbRes p (ν + 1)).Basis) F hsum1.symm hsum2.symm ?_ ?_
      · exact elemAbBasis_snoc_heq p (fun r ↦ 2 * y.1 r) (2 * z.1)
          (by
            funext r
            refine Fin.lastCases ?_ ?_ r <;> simp [Fin.snoc_last, Fin.snoc_castSucc]) rfl
      · exact elemAbBasis_snoc_heq p (fun r ↦ 2 * y.2 r) (2 * z.2)
          (by
            funext r
            refine Fin.lastCases ?_ ?_ r <;> simp [Fin.snoc_last, Fin.snoc_castSucc]) rfl


end Papers.arxiv_2509_16802
