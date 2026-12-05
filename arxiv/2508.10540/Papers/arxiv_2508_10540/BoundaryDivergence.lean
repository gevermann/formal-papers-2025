module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 2 (Part Ia): Combinatorial Leibniz Expansion and Boundary Divergence Telescoping

This module proves the algebraic-combinatorial Pascal inversion and per-order divergence
telescoping identity for the arbitrary-order Noether boundary current `B^{μ_1}` from Section 2
of Nuno Barros e Sá, *"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`),
verified under standard Lean axioms.

## Main Declarations

* `neg_div_boundaryCurrentBVert_order`: per-order divergence telescoping identity showing that at
  each derivative order `j + 1`, `-∂_{μ_1} B^{μ_1}_{vert,(j+1)}` equals the `(j + 1)`-th
  variational term minus `(-1)^{j+1}` times the `(j + 1)`-th Euler–Lagrange contribution.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open scoped ContDiff

/-! ### 1. Multi-Index Concatenation Equivalences -/

private theorem append_snoc_perm {D r s : ℕ} (α' : Fin r → Fin D) (ν : Fin D)
    (β : Fin s → Fin D) :
    ∃ rot : Equiv.Perm (Fin (r + 1 + s)),
      Fin.append (Fin.snoc α' ν) β =
        (Fin.cons ν (Fin.append α' β) ∘ finCongr (by omega)) ∘ rot := by
  let toF : Fin (r + 1 + s) → Fin (r + 1 + s) := fun i ↦
    if h1 : (i : ℕ) < r then ⟨i.1 + 1, by have hi := i.2; omega⟩
    else if (i : ℕ) = r then ⟨0, by omega⟩
    else i
  let invF : Fin (r + 1 + s) → Fin (r + 1 + s) := fun i ↦
    if (i : ℕ) = 0 then ⟨r, by omega⟩
    else if h2 : (i : ℕ) ≤ r then ⟨i.1 - 1, by have hi := i.2; omega⟩
    else i
  have hleft : ∀ i, invF (toF i) = i := by
    intro i
    ext
    dsimp [toF, invF]
    by_cases h1 : (i : ℕ) < r
    · have hle : i.1 + 1 ≤ r := by omega
      simp [h1, hle]
    · by_cases h2 : (i : ℕ) = r
      · simp [h2]
      · have hne0 : ¬(i : ℕ) = 0 := by omega
        have hnle : ¬(i : ℕ) ≤ r := by omega
        simp [h1, h2, hne0, hnle]
  have hright : ∀ i, toF (invF i) = i := by
    intro i
    ext
    dsimp [toF, invF]
    by_cases h1 : (i : ℕ) = 0
    · simp [h1]
    · by_cases h2 : (i : ℕ) ≤ r
      · have hlt : i.1 - 1 < r := by omega
        simp [h1, h2, hlt]; omega
      · have hnlt : ¬(i : ℕ) < r := by omega
        have hne : ¬(i : ℕ) = r := by omega
        simp [h1, h2, hnlt, hne]
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_⟩
  ext i
  simp only [Function.comp_apply, finCongr_apply, Equiv.coe_fn_mk, toF]
  split_ifs with h1 h2
  · have hi : i = Fin.castAdd s (Fin.castSucc ⟨i.1, h1⟩) := by ext; simp
    have hcast : Fin.cast (by omega : r + 1 + s = r + s + 1) ⟨i.1 + 1, by have := i.2; omega⟩ =
        (Fin.castAdd s ⟨i.1, h1⟩).succ := by ext; simp
    conv_lhs => rw [hi, Fin.append_left, Fin.snoc_castSucc]
    rw [hcast, Fin.cons_succ, Fin.append_left]
  · have hi : i = Fin.castAdd s (Fin.last r) := by ext; simpa using h2
    conv_lhs => rw [hi, Fin.append_left, Fin.snoc_last]
    rfl
  · let b : Fin s := ⟨i.1 - (r + 1), by have hi := i.2; omega⟩
    have hi : i = Fin.natAdd (r + 1) b := by ext; simp [b]; omega
    have hcast : Fin.cast (by omega : r + 1 + s = r + s + 1) i =
        (Fin.natAdd r b).succ := by
      ext
      change i.1 = r + b.1 + 1
      dsimp [b]
      omega
    conv_lhs => rw [hi, Fin.append_right]
    rw [hcast, Fin.cons_succ, Fin.append_right]

private theorem append_snoc_cons_eq {D r s : ℕ} (α' : Fin r → Fin D) (ν : Fin D)
    (β : Fin s → Fin D) :
    Fin.append (Fin.snoc α' ν) β = Fin.append α' (Fin.cons ν β) ∘ finCongr (by omega) := by
  ext i
  simp only [Function.comp_apply, finCongr_apply]
  by_cases h1 : (i : ℕ) < r
  · have hi : i = Fin.castAdd s (Fin.castSucc ⟨i.1, h1⟩) := by ext; simp
    have hcast : Fin.cast (by omega : r + 1 + s = r + (s + 1))
        (Fin.castAdd s (Fin.castSucc (⟨i.1, h1⟩ : Fin r))) =
        Fin.castAdd (s + 1) ⟨i.1, h1⟩ := by ext; simp
    rw [hi, Fin.append_left, Fin.snoc_castSucc, hcast, Fin.append_left]
  · by_cases h2 : (i : ℕ) = r
    · have hi : i = Fin.castAdd s (Fin.last r) := by ext; simpa using h2
      have hcast : Fin.cast (by omega : r + 1 + s = r + (s + 1))
          (Fin.castAdd s (Fin.last r)) = Fin.natAdd r 0 := by ext; simp
      rw [hi, Fin.append_left, Fin.snoc_last, hcast, Fin.append_right, Fin.cons_zero]
    · let b : Fin s := ⟨i.1 - (r + 1), by have hi := i.2; omega⟩
      have hi : i = Fin.natAdd (r + 1) b := by ext; simp [b]; omega
      have hcast : Fin.cast (by omega : r + 1 + s = r + (s + 1))
          (Fin.natAdd (r + 1) b) = Fin.natAdd r b.succ := by ext; simp [b]; omega
      rw [hi, Fin.append_right, hcast, Fin.append_right, Fin.cons_succ]

private theorem cons_append_eq {D i j : ℕ} (hij : i ≤ j) (μ₁ : Fin D)
    (α : Fin i → Fin D) (β : Fin (j - i) → Fin D) :
    (Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by omega : j + 1 = i + (j - i) + 1) =
      (Fin.append (Fin.cons μ₁ α) β) ∘ finCongr (by omega : j + 1 = i + 1 + (j - i)) := by
  ext a
  simp only [Function.comp_apply, finCongr_apply]
  by_cases ha0 : (a : ℕ) = 0
  · have haL : Fin.cast (by omega : j + 1 = i + (j - i) + 1) a = 0 := by
      ext; simpa using ha0
    have haR : Fin.cast (by omega : j + 1 = i + 1 + (j - i)) a =
        Fin.castAdd (j - i) 0 := by ext; simpa using ha0
    rw [haL, haR, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
  · by_cases ha1 : (a : ℕ) ≤ i
    · let c : Fin i := ⟨a.1 - 1, by omega⟩
      have haL : Fin.cast (by omega : j + 1 = i + (j - i) + 1) a =
          (Fin.castAdd (j - i) c).succ := by ext; simp [c]; omega
      have haR : Fin.cast (by omega : j + 1 = i + 1 + (j - i)) a =
          Fin.castAdd (j - i) c.succ := by ext; simp [c]; omega
      rw [haL, haR, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
    · let b : Fin (j - i) := ⟨a.1 - (i + 1), by have ha := a.2; omega⟩
      have haL : Fin.cast (by omega : j + 1 = i + (j - i) + 1) a =
          (Fin.natAdd i b).succ := by ext; simp [b]; omega
      have haR : Fin.cast (by omega : j + 1 = i + 1 + (j - i)) a =
          Fin.natAdd (i + 1) b := by ext; simp [b]; omega
      rw [haL, haR, Fin.cons_succ, Fin.append_right, Fin.append_right]

private theorem sum_fin_arrow_eq {D a b : ℕ} (h : a = b)
    (F : (Fin a → Fin D) → ℝ) (G : (Fin b → Fin D) → ℝ)
    (hFG : ∀ β : Fin a → Fin D, F β = G (β ∘ finCongr h.symm)) :
    (∑ β : Fin a → Fin D, F β) = ∑ β : Fin b → Fin D, G β := by
  subst h
  exact Finset.sum_congr rfl fun β _ ↦ hFG β

private theorem iteratedPartial_cast {D a b : ℕ} (h : a = b) (β : Fin a → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (β ∘ finCongr h.symm) f x = iteratedPartial β f x := by
  subst h
  rfl

private theorem append_cast_comp_cast {D p a b n₁ n₂ : ℕ} (hs : a = b)
    (h1 : n₁ = p + a) (h2 : n₂ = n₁) (h3 : n₂ = p + b)
    (α : Fin p → Fin D) (β : Fin a → Fin D) :
    (Fin.append α β ∘ finCongr h1) ∘ finCongr h2 =
      Fin.append α (β ∘ finCongr hs.symm) ∘ finCongr h3 := by
  subst hs
  subst h2
  rfl

private theorem append_snoc_cast_perm {D p q a b : ℕ} (hs : a = b)
    (h1 : q + 1 = p + 1 + a) (h2 : q = p + b)
    (α : Fin p → Fin D) (ν : Fin D) (β : Fin a → Fin D) :
    ∃ rot : Equiv.Perm (Fin (q + 1)),
      Fin.append (Fin.snoc α ν) β ∘ finCongr h1 =
        Fin.cons ν (Fin.append α (β ∘ finCongr hs.symm) ∘ finCongr h2) ∘ rot := by
  subst hs
  obtain ⟨rot, hrot⟩ := append_snoc_perm α ν β
  let rot' : Equiv.Perm (Fin (q + 1)) :=
    (finCongr h1).trans <| rot.trans (finCongr h1.symm)
  refine ⟨rot', ?_⟩
  funext i
  simp only [Function.comp_apply, finCongr_apply, rot', Equiv.trans_apply]
  have h0 := congrFun hrot (Fin.cast h1 i)
  simp only [Function.comp_apply, finCongr_apply] at h0
  rw [h0]
  have hcast : ∀ (k : Fin (p + a + 1)),
      (Fin.cons (α := fun _ : Fin (p + a + 1) ↦ Fin D) ν (Fin.append α β)) k =
        (Fin.cons (α := fun _ : Fin (q + 1) ↦ Fin D) ν
            (Fin.append α (β ∘ finCongr rfl) ∘ finCongr h2))
          (Fin.cast h1.symm (Fin.cast (by omega : p + a + 1 = p + 1 + a) k)) := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have hk0 : Fin.cast h1.symm (Fin.cast (by omega : p + a + 1 = p + 1 + a) 0) =
          (0 : Fin (q + 1)) := by ext; simp
      rw [hk0, Fin.cons_zero, Fin.cons_zero]
    · have hks : Fin.cast h1.symm (Fin.cast (by omega : p + a + 1 = p + 1 + a) j.succ) =
          (Fin.cast h2.symm j).succ := by ext; simp
      rw [hks, Fin.cons_succ, Fin.cons_succ, Function.comp_apply, finCongr_apply]
      congr 1
  exact hcast (Fin.cast (by omega : p + 1 + a = p + a + 1) (rot (Fin.cast h1 i)))

/-! ### 2. Contracted Pascal-Leibniz Expansion and Binomial Inversion -/

private theorem contracted_leibniz_pascal {D : ℕ} :
    ∀ (r s : ℕ)
      (P : (Fin (r + s) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
      (u : EuclideanSpace ℝ (Fin D) → ℝ),
      (∀ γ, ContDiff ℝ ∞ (P γ)) →
      (∀ y, IsTotallySymmetric (fun γ ↦ P γ y)) →
      ContDiff ℝ ∞ u →
      ∀ x : EuclideanSpace ℝ (Fin D),
        ∑ α : Fin r → Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α (fun y ↦ P (Fin.append α β) y * iteratedPartial β u y) x =
        ∑ p : Fin (r + 1), (Nat.choose r p.1 : ℝ) *
          ∑ α : Fin p.1 → Fin D, ∑ β : Fin (r + s - p.1) → Fin D,
            iteratedPartial α (P ((Fin.append α β) ∘ finCongr (by omega))) x *
              iteratedPartial β u x
  | 0, s, P, u, _, _, _, x => by
    simp only [iteratedPartial_zero_order]
    have huniq : ∀ α : Fin 0 → Fin D, α = Fin.elim0 := fun α ↦ funext fun i ↦ Fin.elim0 i
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin D)
      (fun α _ hne ↦ absurd (huniq α) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin D)
      (fun α _ hne ↦ absurd (huniq α) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine sum_fin_arrow_eq (by omega : s = 0 + s - 0) _ _ fun β ↦ ?_
    rw [iteratedPartial_zero_order, iteratedPartial_cast (by omega : s = 0 + s - 0) β u x]
    congr 2
    ext i
    simp [Fin.append, Fin.addCases]
  | r + 1, s, P, u, hP_cd, hP_sym, hu_cd, x => by
    have hsplit_sum :
        ∑ α : Fin (r + 1) → Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α (fun y ↦ P (Fin.append α β) y * iteratedPartial β u y) x =
        ∑ α' : Fin r → Fin D, ∑ ν : Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α' (partialDeriv ν
            (fun y ↦ P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial β u y)) x := by
      let eSnoc : ((Fin r → Fin D) × Fin D) ≃ (Fin (r + 1) → Fin D) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun α ↦ (Fin.init α, α (Fin.last r))
          left_inv := fun p ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp)
          right_inv := fun α ↦ Fin.snoc_init_self α }
      have heq :
          ∑ α : Fin (r + 1) → Fin D, ∑ β : Fin s → Fin D,
            iteratedPartial α (fun y ↦ P (Fin.append α β) y * iteratedPartial β u y) x =
          ∑ p : (Fin r → Fin D) × Fin D, ∑ β : Fin s → Fin D,
            iteratedPartial (Fin.snoc p.1 p.2)
              (fun y ↦ P (Fin.append (Fin.snoc p.1 p.2) β) y * iteratedPartial β u y) x :=
        (Fintype.sum_equiv eSnoc
          (fun p ↦ ∑ β : Fin s → Fin D,
            iteratedPartial (Fin.snoc p.1 p.2)
              (fun y ↦ P (Fin.append (Fin.snoc p.1 p.2) β) y * iteratedPartial β u y) x)
          (fun α ↦ ∑ β : Fin s → Fin D,
            iteratedPartial α (fun y ↦ P (Fin.append α β) y * iteratedPartial β u y) x)
          (fun _ ↦ rfl)).symm
      rw [heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun β _ ↦ iteratedPartial_snoc α' ν _ x
    rw [hsplit_sum]
    have hleib : ∀ (α' : Fin r → Fin D) (ν : Fin D) (β : Fin s → Fin D),
        iteratedPartial α' (partialDeriv ν
          (fun y ↦ P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial β u y)) x =
        iteratedPartial α' (fun y ↦
          partialDeriv ν (P (Fin.append (Fin.snoc α' ν) β)) y * iteratedPartial β u y) x +
        iteratedPartial α' (fun y ↦
          P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial (Fin.cons ν β) u y) x := by
      intro α' ν β
      have hfun : partialDeriv ν
          (fun y ↦ P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial β u y) =
          fun y ↦
            partialDeriv ν (P (Fin.append (Fin.snoc α' ν) β)) y * iteratedPartial β u y +
            P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial (Fin.cons ν β) u y := by
        ext y
        rw [partialDeriv_mul ν
          ((hP_cd _).differentiable (by simp) y)
          ((contDiff_top_iteratedPartial β hu_cd).differentiable (by simp) y),
          iteratedPartial_cons]
      rw [hfun]
      exact iteratedPartial_add α'
        ((contDiff_top_partialDeriv ν (hP_cd _)).mul (contDiff_top_iteratedPartial β hu_cd))
        ((hP_cd _).mul (contDiff_top_iteratedPartial (Fin.cons ν β) hu_cd)) x
    simp_rw [hleib, Finset.sum_add_distrib]
    let P₁ : (Fin (r + s) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun γ y ↦ ∑ ν : Fin D, partialDeriv ν (P (Fin.cons ν γ ∘ finCongr (by omega))) y
    have hP₁_cd : ∀ γ, ContDiff ℝ ∞ (P₁ γ) := fun γ ↦
      ContDiff.sum fun ν _ ↦ contDiff_top_partialDeriv ν (hP_cd _)
    have hP₁_sym : ∀ y, IsTotallySymmetric (fun γ ↦ P₁ γ y) := by
      intro y σ γ
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      let τ : Equiv.Perm (Fin ((r + s) + 1)) :=
        { toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
          invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
          left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
          right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
      let σ' : Equiv.Perm (Fin (r + 1 + s)) :=
        (finCongr (by omega : r + 1 + s = (r + s) + 1)).trans <|
          τ.trans (finCongr (by omega))
      have hcomp : Fin.cons ν (γ ∘ σ) ∘ finCongr (by omega) =
          (Fin.cons ν γ ∘ finCongr (by omega)) ∘ σ' := by
        ext i
        have hσ' : (finCongr (by omega : r + 1 + s = (r + s) + 1)) (σ' i) =
            τ (finCongr (by omega : r + 1 + s = (r + s) + 1) i) := rfl
        simp only [Function.comp_apply, hσ']
        cases finCongr (by omega : r + 1 + s = (r + s) + 1) i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have heq : P (Fin.cons ν (γ ∘ σ) ∘ finCongr (by omega)) =
          P (Fin.cons ν γ ∘ finCongr (by omega)) := by
        ext z
        rw [hcomp]
        exact hP_sym z σ' _
      rw [heq]
    have hP_snoc_cons : ∀ (α' : Fin r → Fin D) (ν : Fin D) (β : Fin s → Fin D) y,
        P (Fin.append (Fin.snoc α' ν) β) y =
          P (Fin.cons ν (Fin.append α' β) ∘ finCongr (by omega)) y := by
      intro α' ν β y
      obtain ⟨rot, hrot⟩ := append_snoc_perm α' ν β
      rw [hrot]
      exact hP_sym y rot _
    have hsum1 :
        ∑ α' : Fin r → Fin D, ∑ ν : Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α' (fun y ↦
            partialDeriv ν (P (Fin.append (Fin.snoc α' ν) β)) y * iteratedPartial β u y) x =
        ∑ α' : Fin r → Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α' (fun y ↦ P₁ (Fin.append α' β) y * iteratedPartial β u y) x := by
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← iteratedPartial_sum α' Finset.univ (fun ν _ ↦
        (contDiff_top_partialDeriv ν (hP_cd _)).mul (contDiff_top_iteratedPartial β hu_cd)) x]
      congr 1
      ext y
      simp only [P₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show P (Fin.append (Fin.snoc α' ν) β) =
        P (Fin.cons ν (Fin.append α' β) ∘ finCongr (by omega)) from
          funext fun z ↦ hP_snoc_cons α' ν β z]
    let P₂ : (Fin (r + (s + 1)) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun γ y ↦ P (γ ∘ finCongr (by omega)) y
    have hP₂_cd : ∀ γ, ContDiff ℝ ∞ (P₂ γ) := fun γ ↦ hP_cd _
    have hP₂_sym : ∀ y, IsTotallySymmetric (fun γ ↦ P₂ γ y) := by
      intro y σ γ
      let σ' : Equiv.Perm (Fin (r + 1 + s)) :=
        (finCongr (by omega : r + 1 + s = r + (s + 1))).trans <|
          σ.trans (finCongr (by omega))
      have hcomp : (γ ∘ σ) ∘ finCongr (by omega : r + 1 + s = r + (s + 1)) =
          (γ ∘ finCongr (by omega : r + 1 + s = r + (s + 1))) ∘ σ' := by
        ext i; simp [σ']
      dsimp only [P₂]
      rw [hcomp]
      exact hP_sym y σ' _
    have hsum2 :
        ∑ α' : Fin r → Fin D, ∑ ν : Fin D, ∑ β : Fin s → Fin D,
          iteratedPartial α' (fun y ↦
            P (Fin.append (Fin.snoc α' ν) β) y * iteratedPartial (Fin.cons ν β) u y) x =
        ∑ α' : Fin r → Fin D, ∑ β' : Fin (s + 1) → Fin D,
          iteratedPartial α' (fun y ↦ P₂ (Fin.append α' β') y * iteratedPartial β' u y) x := by
      let eCons : (Fin D × (Fin s → Fin D)) ≃ (Fin (s + 1) → Fin D) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun β' ↦ (β' 0, Fin.tail β')
          left_inv := fun p ↦ Prod.ext (by simp) (by simp)
          right_inv := fun β' ↦ Fin.cons_self_tail β' }
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eCons _ _ fun ⟨ν, β⟩ ↦ ?_
      simp only [eCons, Equiv.coe_fn_mk, P₂]
      congr 1
      ext y
      congr 1
      rw [append_snoc_cons_eq α' ν β]
    rw [hsum1, hsum2,
      contracted_leibniz_pascal r s P₁ u hP₁_cd hP₁_sym hu_cd x,
      contracted_leibniz_pascal r (s + 1) P₂ u hP₂_cd hP₂_sym hu_cd x]
    let Q : (p : ℕ) → p ≤ r + 1 → ℝ := fun p _ ↦
      ∑ α : Fin p → Fin D, ∑ β : Fin (r + 1 + s - p) → Fin D,
        iteratedPartial α (P (Fin.append α β ∘ finCongr (by omega))) x *
          iteratedPartial β u x
    have hQ1 : ∀ p : Fin (r + 1),
        ∑ α : Fin p.1 → Fin D, ∑ β : Fin (r + s - p.1) → Fin D,
          iteratedPartial α (P₁ (Fin.append α β ∘ finCongr (by omega))) x *
            iteratedPartial β u x =
        Q (p.1 + 1) (by omega) := by
      intro p
      dsimp only [Q, P₁]
      let eSnocP : ((Fin p.1 → Fin D) × Fin D) ≃ (Fin (p.1 + 1) → Fin D) :=
        { toFun := fun q ↦ Fin.snoc q.1 q.2
          invFun := fun α ↦ (Fin.init α, α (Fin.last p.1))
          left_inv := fun q ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp)
          right_inv := fun α ↦ Fin.snoc_init_self α }
      have hlen : r + s - p.1 = r + 1 + s - (p.1 + 1) := by omega
      symm
      have heq_p :
          ∑ α : Fin (p.1 + 1) → Fin D, ∑ β : Fin (r + 1 + s - (p.1 + 1)) → Fin D,
            iteratedPartial α (P (Fin.append α β ∘ finCongr (by omega))) x *
              iteratedPartial β u x =
          ∑ q : (Fin p.1 → Fin D) × Fin D, ∑ β : Fin (r + 1 + s - (p.1 + 1)) → Fin D,
            iteratedPartial (Fin.snoc q.1 q.2)
              (P (Fin.append (Fin.snoc q.1 q.2) β ∘ finCongr (by omega))) x *
              iteratedPartial β u x :=
        (Fintype.sum_equiv eSnocP
          (fun q ↦ ∑ β : Fin (r + 1 + s - (p.1 + 1)) → Fin D,
            iteratedPartial (Fin.snoc q.1 q.2)
              (P (Fin.append (Fin.snoc q.1 q.2) β ∘ finCongr (by omega))) x *
              iteratedPartial β u x)
          (fun α ↦ ∑ β : Fin (r + 1 + s - (p.1 + 1)) → Fin D,
            iteratedPartial α (P (Fin.append α β ∘ finCongr (by omega))) x *
              iteratedPartial β u x)
          (fun _ ↦ rfl)).symm
      rw [heq_p, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      have hsum_step :
          ∑ β : Fin (r + 1 + s - (p.1 + 1)) → Fin D, ∑ ν : Fin D,
            iteratedPartial (Fin.snoc α ν)
              (P (Fin.append (Fin.snoc α ν) β ∘ finCongr (by omega))) x *
            iteratedPartial β u x =
          ∑ β : Fin (r + s - p.1) → Fin D, ∑ ν : Fin D,
            iteratedPartial (Fin.snoc α ν)
              (P (Fin.append (Fin.snoc α ν) (β ∘ finCongr hlen.symm) ∘ finCongr (by omega))) x *
            iteratedPartial (β ∘ finCongr hlen.symm) u x := by
        refine sum_fin_arrow_eq hlen.symm _ _ fun β ↦ ?_
        rfl
      rw [hsum_step]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hβ_eq : iteratedPartial (β ∘ finCongr hlen.symm) u x = iteratedPartial β u x :=
        iteratedPartial_cast hlen β u x
      have h1eq : r + 1 + s = p.1 + 1 + (r + 1 + s - (p.1 + 1)) := by omega
      have h2eq : r + s = p.1 + (r + s - p.1) := by omega
      have h3eq : r + 1 + s = r + s + 1 := by omega
      have hsum_nu : iteratedPartial α (fun y ↦ ∑ ν : Fin D,
          partialDeriv ν (P (Fin.cons ν (Fin.append α β ∘ finCongr h2eq) ∘
            finCongr h3eq)) y) x =
          ∑ ν : Fin D, iteratedPartial α
            (partialDeriv ν (P (Fin.cons ν (Fin.append α β ∘ finCongr h2eq) ∘
              finCongr h3eq))) x :=
        iteratedPartial_sum α Finset.univ (fun ν _ ↦ contDiff_top_partialDeriv ν (hP_cd _)) x
      have hL : ∀ ν : Fin D,
          iteratedPartial (Fin.snoc α ν)
            (P (Fin.append (Fin.snoc α ν) (β ∘ finCongr hlen.symm) ∘ finCongr (by omega))) x =
          iteratedPartial α (partialDeriv ν
            (P (Fin.cons ν (Fin.append α β ∘ finCongr h2eq) ∘ finCongr h3eq))) x := by
        intro ν
        rw [iteratedPartial_snoc]
        congr 2
        ext y
        have h1eq' : r + s + 1 = p.1 + 1 + (r + 1 + s - (p.1 + 1)) := by omega
        obtain ⟨rot, hrot⟩ := append_snoc_cast_perm hlen.symm h1eq' h2eq α ν
          (β ∘ finCongr hlen.symm)
        have hcomp_id : (β ∘ finCongr hlen.symm) ∘ finCongr hlen.symm.symm = β := by
          ext a
          simp [Function.comp_apply, finCongr_apply]
        rw [hcomp_id] at hrot
        let rot' : Equiv.Perm (Fin (r + 1 + s)) :=
          (finCongr h3eq).trans <| rot.trans (finCongr h3eq.symm)
        have hrot'' : Fin.append (Fin.snoc α ν) (β ∘ finCongr hlen.symm) ∘ finCongr h1eq =
            (Fin.cons ν (Fin.append α β ∘ finCongr h2eq) ∘ finCongr h3eq) ∘ rot' := by
          funext i
          simp only [Function.comp_apply, finCongr_apply, rot', Equiv.trans_apply]
          have h := congrFun hrot (Fin.cast h3eq i)
          simpa [Function.comp_apply, finCongr_apply] using h
        rw [hrot'']
        exact hP_sym y rot' _
      simp_rw [hL, hβ_eq]
      rw [hsum_nu, Finset.sum_mul]
    have hQ2 : ∀ p : Fin (r + 1),
        ∑ α : Fin p.1 → Fin D, ∑ β : Fin (r + (s + 1) - p.1) → Fin D,
          iteratedPartial α (P₂ (Fin.append α β ∘ finCongr (by omega))) x *
            iteratedPartial β u x =
        Q p.1 (by omega) := by
      intro p
      dsimp only [Q, P₂]
      have hlen : r + (s + 1) - p.1 = r + 1 + s - p.1 := by omega
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      refine sum_fin_arrow_eq hlen _ _ fun β ↦ ?_
      rw [iteratedPartial_cast hlen β u x,
        append_cast_comp_cast hlen (by omega) (by omega) (by omega) α β]
    simp_rw [hQ1, hQ2]
    rw [Fin.sum_univ_succ
        (f := fun p : Fin (r + 2) ↦ (Nat.choose (r + 1) p.1 : ℝ) * Q p.1 (by omega)),
      Fin.sum_univ_castSucc
        (f := fun p : Fin (r + 1) ↦ (Nat.choose r p.1 : ℝ) * Q (p.1 + 1) (by omega)),
      Fin.sum_univ_succ
        (f := fun p : Fin (r + 1) ↦ (Nat.choose r p.1 : ℝ) * Q p.1 (by omega))]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Fin.val_last,
      Nat.choose_self, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (r + 1) ↦
      (Nat.choose (r + 1) (p.1 + 1) : ℝ) * Q (p.1 + 1) (by omega))]
    simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Fin.val_castSucc]
    have hmid :
        ∑ i : Fin r, (Nat.choose (r + 1) (i.1 + 1) : ℝ) * Q (i.1 + 1) (by omega) =
        ∑ i : Fin r, (Nat.choose r i.1 : ℝ) * Q (i.1 + 1) (by omega) +
        ∑ i : Fin r, (Nat.choose r (i.1 + 1) : ℝ) * Q (i.1 + 1) (by omega) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [hmid]
    ring

private theorem alt_choose_mul_choose_sum (m p : ℕ) (hm : 1 ≤ m) (hp : p ≤ m) :
    ∑ k ∈ Finset.Icc (max 1 p) m,
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (Nat.choose k p : ℝ) =
      if p = 0 then -1 else if p = m then (-1 : ℝ) ^ m else 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [max_eq_left (Nat.zero_le 1), Nat.choose_zero_right, Nat.cast_one, mul_one,
      ↓reduceIte]
    have hfull : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) = 0 := by
      have hb := add_pow (-1 : ℝ) (1 : ℝ) m
      simp only [neg_add_cancel, one_pow, mul_one] at hb
      rw [← hb, zero_pow (by omega)]
    have hsplit : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) =
        1 + ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) := by
      rw [Finset.range_eq_Ico]
      have hIco : Finset.Ico 0 (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp
    rw [hsplit] at hfull
    linarith
  · simp only [hp0, ↓reduceIte]
    have hmax : max 1 p = p := Nat.max_eq_right (Nat.pos_of_ne_zero hp0)
    rw [hmax]
    have hident : ∀ k ∈ Finset.Icc p m,
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (Nat.choose k p : ℝ) =
        (Nat.choose m p : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose (m - p) (k - p) : ℝ)) := by
      intro k hk
      have hpk : p ≤ k := (Finset.mem_Icc.mp hk).1
      have hnat : Nat.choose m k * Nat.choose k p = Nat.choose m p * Nat.choose (m - p) (k - p) :=
        Nat.choose_mul hpk
      have hreal : (Nat.choose m k : ℝ) * (Nat.choose k p : ℝ) =
          (Nat.choose m p : ℝ) * (Nat.choose (m - p) (k - p) : ℝ) := by
        exact_mod_cast hnat
      calc
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (Nat.choose k p : ℝ)
            = (-1 : ℝ) ^ k * ((Nat.choose m k : ℝ) * (Nat.choose k p : ℝ)) := by ring
        _ = (-1 : ℝ) ^ k * ((Nat.choose m p : ℝ) * (Nat.choose (m - p) (k - p) : ℝ)) := by
            rw [hreal]
        _ = (Nat.choose m p : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose (m - p) (k - p) : ℝ)) := by ring
    rw [Finset.sum_congr rfl hident, ← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Icc p m, (-1 : ℝ) ^ k * (Nat.choose (m - p) (k - p) : ℝ) =
        (-1 : ℝ) ^ p * ∑ j ∈ Finset.range (m - p + 1),
          (-1 : ℝ) ^ j * (Nat.choose (m - p) j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ k - p) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1 : p ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
        have hk2 : p ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
        dsimp only at heq
        omega
      · intro j hj
        have hj' : j < m - p + 1 := Finset.mem_range.mp hj
        exact ⟨j + p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k hk
        have hpk : p ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ p * (-1 : ℝ) ^ (k - p) := by
          rw [← pow_add, Nat.add_sub_of_le hpk]
        rw [hpow]
        ring
    rw [hshift]
    have hb := add_pow (-1 : ℝ) (1 : ℝ) (m - p)
    simp only [neg_add_cancel, one_pow, mul_one] at hb
    rw [← hb]
    by_cases hpm : p = m
    · subst hpm
      simp
    · have hpos : m - p ≠ 0 := by omega
      simp [hpm, zero_pow hpos]

/-- Per-order divergence telescoping identity for the vertical boundary current `B^{μ_1}`:
at each derivative order `j + 1`, `-∂_{μ_1} B^{μ_1}_{vert,(j+1)}` equals the `(j + 1)`-th
variational term minus the `(j + 1)`-th Euler–Lagrange contribution multiplied by `u`. -/
theorem neg_div_boundaryCurrentBVert_order {D : ℕ} (j : ℕ)
    (P : (Fin (j + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ)
    (hP_cd : ∀ γ, ContDiff ℝ ∞ (P γ))
    (hP_sym : ∀ y, IsTotallySymmetric (fun γ ↦ P γ y))
    (hu_cd : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin D)) :
    -spacetimeDiv (fun μ₁ y ↦ ∑ i : Fin (j + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
          ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j - i.1) → Fin D,
            iteratedPartial α (fun z ↦
              P ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
                omega)) z *
                iteratedPartial β u z) y) x =
      ∑ μ : Fin (j + 1) → Fin D, P μ x * iteratedPartial μ u x -
        (-1 : ℝ) ^ (j + 1) * (∑ μ : Fin (j + 1) → Fin D, iteratedPartial μ (P μ) x) * u x := by
  simp only [spacetimeDiv_apply]
  have hdiv : ∀ μ₁ : Fin D,
      partialDeriv μ₁ (fun y ↦ ∑ i : Fin (j + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
          ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j - i.1) → Fin D,
            iteratedPartial α (fun z ↦
              P ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
                omega)) z *
                iteratedPartial β u z) y) x =
      ∑ i : Fin (j + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
          ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j - i.1) → Fin D,
            iteratedPartial (Fin.cons μ₁ α) (fun z ↦
              P ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
                omega)) z *
                iteratedPartial β u z) x := by
    intro μ₁
    rw [partialDeriv_sum μ₁ Finset.univ fun i _ ↦ (contDiff_const.mul <| ContDiff.sum fun α _ ↦
      ContDiff.sum fun β _ ↦ contDiff_top_iteratedPartial α <|
        (hP_cd _).mul (contDiff_top_iteratedPartial β hu_cd)).differentiable (by simp) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_const_mul,
      partialDeriv_sum μ₁ Finset.univ fun α _ ↦ (ContDiff.sum fun β _ ↦
        contDiff_top_iteratedPartial α <|
          (hP_cd _).mul (contDiff_top_iteratedPartial β hu_cd)).differentiable (by simp) x]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_sum μ₁ Finset.univ fun β _ ↦ (contDiff_top_iteratedPartial α <|
      (hP_cd _).mul (contDiff_top_iteratedPartial β hu_cd)).differentiable (by simp) x]
    refine Finset.sum_congr rfl fun β _ ↦ (iteratedPartial_cons μ₁ α _ x).symm
  simp_rw [hdiv]
  rw [Finset.sum_comm]
  have hcombine : ∀ i : Fin (j + 1),
      ∑ μ₁ : Fin D, (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
        ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j - i.1) → Fin D,
          iteratedPartial (Fin.cons μ₁ α) (fun z ↦
            P ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
              have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
              omega)) z *
              iteratedPartial β u z) x =
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
        ∑ p : Fin (i.1 + 2), (Nat.choose (i.1 + 1) p.1 : ℝ) *
          ∑ α : Fin p.1 → Fin D, ∑ β : Fin (j + 1 - p.1) → Fin D,
            iteratedPartial α (P (Fin.append α β ∘ finCongr (by omega))) x *
              iteratedPartial β u x := by
    intro i
    have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
    rw [← Finset.mul_sum]
    congr 1
    let eCons : (Fin D × (Fin i.1 → Fin D)) ≃ (Fin (i.1 + 1) → Fin D) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, Fin.tail α)
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun α ↦ Fin.cons_self_tail α }
    have hreidx :
        ∑ μ₁ : Fin D, ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j - i.1) → Fin D,
          iteratedPartial (Fin.cons μ₁ α) (fun z ↦
            P ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by omega)) z *
              iteratedPartial β u z) x =
        ∑ α' : Fin (i.1 + 1) → Fin D, ∑ β : Fin (j - i.1) → Fin D,
          iteratedPartial α' (fun z ↦
            P ((Fin.append α' β) ∘ finCongr (by omega)) z * iteratedPartial β u z) x := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eCons _ _ fun ⟨μ₁, α⟩ ↦ ?_
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [eCons, Equiv.coe_fn_mk]
      congr 1
      ext z
      rw [cons_append_eq hi μ₁ α β]
    rw [hreidx]
    let Pi : (Fin ((i.1 + 1) + (j - i.1)) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun γ y ↦ P (γ ∘ finCongr (by omega)) y
    have hPi_cd : ∀ γ, ContDiff ℝ ∞ (Pi γ) := fun γ ↦ hP_cd _
    have hPi_sym : ∀ y, IsTotallySymmetric (fun γ ↦ Pi γ y) := by
      intro y σ γ
      let σ' : Equiv.Perm (Fin (j + 1)) :=
        (finCongr (by omega : j + 1 = (i.1 + 1) + (j - i.1))).trans <|
          σ.trans (finCongr (by omega))
      have hcomp : (γ ∘ σ) ∘ finCongr (by omega : j + 1 = i.1 + 1 + (j - i.1)) =
          (γ ∘ finCongr (by omega : j + 1 = i.1 + 1 + (j - i.1))) ∘ σ' := by
        ext a; simp [σ']
      dsimp only [Pi]
      rw [hcomp]
      exact hP_sym y σ' _
    rw [contracted_leibniz_pascal (i.1 + 1) (j - i.1) Pi u hPi_cd hPi_sym hu_cd x]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : p.1 ≤ i.1 + 1 := Nat.lt_succ_iff.mp p.2
    have hlen : i.1 + 1 + (j - i.1) - p.1 = j + 1 - p.1 := by omega
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [Pi]
    refine sum_fin_arrow_eq hlen _ _ fun β ↦ ?_
    rw [iteratedPartial_cast hlen β u x]
    have h1eq : i.1 + 1 + (j - i.1) = p.1 + (i.1 + 1 + (j - i.1) - p.1) := by omega
    have h2eq : j + 1 = i.1 + 1 + (j - i.1) := by omega
    have h3eq : j + 1 = p.1 + (j + 1 - p.1) := by omega
    rw [append_cast_comp_cast hlen h1eq h2eq h3eq α β]
  simp_rw [hcombine]
  let Q : (p : ℕ) → p ≤ j + 1 → ℝ := fun p _ ↦
    ∑ α : Fin p → Fin D, ∑ β : Fin (j + 1 - p) → Fin D,
      iteratedPartial α (P (Fin.append α β ∘ finCongr (by omega))) x *
        iteratedPartial β u x
  have hQ_eval :
      ∑ i : Fin (j + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
          ∑ p : Fin (i.1 + 2), (Nat.choose (i.1 + 1) p.1 : ℝ) *
            Q p.1 (Nat.lt_succ_iff.mp p.2 |>.trans i.2) =
      ∑ p ∈ Finset.range (j + 2),
        (∑ k ∈ Finset.Icc (max 1 p) (j + 1),
          (-1 : ℝ) ^ k * (Nat.choose (j + 1) k : ℝ) * (Nat.choose k p : ℝ)) *
          (if hp : p ≤ j + 1 then Q p hp else 0) := by
    have hlhs :
        ∑ i : Fin (j + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
            ∑ p : Fin (i.1 + 2), (Nat.choose (i.1 + 1) p.1 : ℝ) *
              Q p.1 (Nat.lt_succ_iff.mp p.2 |>.trans i.2) =
        ∑ k ∈ Finset.Icc 1 (j + 1), ∑ p ∈ Finset.range (j + 2),
          if p ≤ k then
            (-1 : ℝ) ^ k * (Nat.choose (j + 1) k : ℝ) * (Nat.choose k p : ℝ) *
              (if hp : p ≤ j + 1 then Q p hp else 0)
          else 0 := by
      refine Finset.sum_nbij (fun i : Fin (j + 1) ↦ i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h
        dsimp only at h
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        rw [Finset.mul_sum]
        symm
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (j + 2)).filter (fun p ↦ p ≤ i.1 + 1) =
            Finset.range (i.1 + 2) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
        have hrange : ∀ f : ℕ → ℝ, ∑ p ∈ Finset.range (i.1 + 2), f p =
            ∑ p : Fin (i.1 + 2), f p.1 := fun f ↦ (Fin.sum_univ_eq_sum_range f (i.1 + 2)).symm
        rw [hrange]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp' : p.1 ≤ j + 1 := Nat.lt_succ_iff.mp p.2 |>.trans i.2
        simp only [hp', ↓reduceDIte]
        ring
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (j + 1)).filter (fun k ↦ p ≤ k) =
        Finset.Icc (max 1 p) (j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.max_le]
      omega
    rw [hfilt]
  change -(∑ i : Fin (j + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j + 1) (i.1 + 1) : ℝ) *
        ∑ p : Fin (i.1 + 2), (Nat.choose (i.1 + 1) p.1 : ℝ) *
          Q p.1 (Nat.lt_succ_iff.mp p.2 |>.trans i.2)) = _
  rw [hQ_eval]
  have hterm : ∀ p ∈ Finset.range (j + 2),
      (∑ k ∈ Finset.Icc (max 1 p) (j + 1),
        (-1 : ℝ) ^ k * (Nat.choose (j + 1) k : ℝ) * (Nat.choose k p : ℝ)) *
        (if hp : p ≤ j + 1 then Q p hp else 0) =
      if p = 0 then -Q 0 (Nat.zero_le _)
      else if p = j + 1 then (-1 : ℝ) ^ (j + 1) * Q (j + 1) le_rfl
      else 0 := by
    intro p hp
    have hp_le : p ≤ j + 1 := by simp only [Finset.mem_range] at hp; omega
    rw [alt_choose_mul_choose_sum (j + 1) p (Nat.le_add_left 1 j) hp_le]
    simp only [hp_le, ↓reduceDIte]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hpm : p = j + 1
      · subst hpm; simp
      · simp [hp0, hpm]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eval :
      ∑ p ∈ Finset.range (j + 2),
        (if p = 0 then -Q 0 (Nat.zero_le _)
         else if p = j + 1 then (-1 : ℝ) ^ (j + 1) * Q (j + 1) le_rfl
         else 0) =
      -Q 0 (Nat.zero_le _) + (-1 : ℝ) ^ (j + 1) * Q (j + 1) le_rfl := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range j,
        (if k + 1 = 0 then -Q 0 (Nat.zero_le _)
         else if k + 1 = j + 1 then (-1 : ℝ) ^ (j + 1) * Q (j + 1) le_rfl
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ j + 1 := by omega
      simp only [h1, ↓reduceIte, h2]
    rw [hmid]
    have hne0 : j + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    ring
  rw [hsum_eval]
  have hQ0 : Q 0 (Nat.zero_le _) = ∑ μ : Fin (j + 1) → Fin D, P μ x * iteratedPartial μ u x := by
    dsimp only [Q]
    have huniq : ∀ α : Fin 0 → Fin D, α = Fin.elim0 := fun α ↦ funext fun a ↦ Fin.elim0 a
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin D)
      (fun α _ hne ↦ absurd (huniq α) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [iteratedPartial_zero_order]
    have harg : Fin.append (Fin.elim0 : Fin 0 → Fin D) μ ∘ finCongr (by omega) = μ := by
      ext a
      simp [Fin.append, Fin.addCases]
    rw [harg]
  have hQm_aux : ∀ (μ : Fin (j + 1) → Fin D) (k : ℕ) (hk : k = 0) (β₀ : Fin k → Fin D)
      (harg : Fin.append μ β₀ ∘ finCongr (by omega : j + 1 = j + 1 + k) = μ),
      iteratedPartial μ (P (Fin.append μ β₀ ∘ finCongr (by omega))) x * iteratedPartial β₀ u x =
        iteratedPartial μ (P μ) x * u x := by
    intro μ k hk β₀ harg
    subst hk
    rw [harg]
    simp [iteratedPartial_zero_order]
  have hQm : Q (j + 1) le_rfl =
      (∑ μ : Fin (j + 1) → Fin D, iteratedPartial μ (P μ) x) * u x := by
    dsimp only [Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hlen : j + 1 - (j + 1) = 0 := Nat.sub_self _
    let β₀ : Fin (j + 1 - (j + 1)) → Fin D := fun i ↦ Fin.elim0 (finCongr hlen i)
    have huniq : ∀ β : Fin (j + 1 - (j + 1)) → Fin D, β = β₀ := by
      intro β; ext i; exact Fin.elim0 (finCongr hlen i)
    rw [Finset.sum_eq_single β₀ (fun β _ hne ↦ absurd (huniq β) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have harg : Fin.append μ β₀ ∘ finCongr (by omega) = μ := by
      ext a
      have ha : (finCongr (by omega : j + 1 = (j + 1) + (j + 1 - (j + 1))) a) =
          Fin.castAdd (j + 1 - (j + 1)) a := by ext; simp
      rw [Function.comp_apply, ha, Fin.append_left]
    exact hQm_aux μ (j + 1 - (j + 1)) hlen β₀ harg
  rw [hQ0, hQm]
  ring

end Papers.arxiv_2508_10540
