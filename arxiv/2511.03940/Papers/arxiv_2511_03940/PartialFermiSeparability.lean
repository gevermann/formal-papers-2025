module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.FourierSquareIdentity
public import PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Partial Fermi Isospectrality and Separability Transfer (`arXiv:2511.03940`)

This module formalizes Section 3 (Theorem `\ref{thmferst}`, Theorem `\ref{theofer1}`, the
`(d₁,...,d_{r-1}) ⊕ dᵣ`-separability transfer theorem, and Corollary `\ref{maincorfermi}`) from
Jifeng Chu, Kang Lyu, and Chuan-Fu Yang, *Weak separability and partial Fermi isospectrality of
discrete periodic Schrödinger operators* (`arXiv:2511.03940v1`), together with an explicit
non-vacuity witness on non-trivial separable periodic potentials, proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

variable {d : ℕ} {q : Fin d → ℕ}

private lemma eq_of_infinite_exp_real_eval_eq (P Q : Polynomial ℂ)
    (h : ∀ r : ℝ, P.eval ((Real.exp r : ℝ) : ℂ) = Q.eval ((Real.exp r : ℝ) : ℂ)) :
    P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_range_of_injective
      (Complex.ofReal_injective.comp Real.exp_injective)).mono
        (by rintro _ ⟨r, rfl⟩; exact h r))

private lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

private lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]

private lemma shiftFundDomEquiv_apply (hq : ∀ j, 0 < q j) (l n : FundDom q) :
    shiftFundDomEquiv hq l n = intToFundDom hq (fundDomToInt n + fundDomToInt l) := by
  ext j; simp only [shiftFundDomEquiv_apply_val, intToFundDom_apply, Pi.add_apply,
    fundDomToInt_apply]
  rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]

/-! ### 3. Three-Coordinate Root-of-Unity Extraction and `(s, t)`-Separability Transfer -/

/-- Embed a 3-vector `z₃` onto coordinates `(s, t, u)` and `0` elsewhere. -/
private def liftThreeCoord (s t u : Fin d) (z₃ : Fin 3 → ℂ) : Fin d → ℂ :=
  fun j ↦ if j = s then z₃ 0 else if j = t then z₃ 1 else if j = u then z₃ 2 else 0

private lemma liftThreeCoord_update_zero {s t u : Fin d} (hst : s ≠ t) (hsu : s ≠ u)
    (z₃ : Fin 3 → ℂ) (x : ℂ) :
    liftThreeCoord s t u ![z₃ 0 + x, z₃ 1, z₃ 2] =
      Function.update (liftThreeCoord s t u z₃) s (liftThreeCoord s t u z₃ s + x) := by
  ext j; simp only [liftThreeCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Function.update_apply]
  split_ifs with hjs hjt hju <;> simp_all

private lemma alpha_liftThreeCoord {S : Finset (Fin d)} {s t u : Fin d}
    (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (z₃ : Fin 3 → ℂ) (m : FundDom q) :
    alpha q S (liftThreeCoord s t u z₃) m =
      ∑ i : Fin 3,
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) *
          z₃ i := by
  simp only [alpha_apply, liftThreeCoord, mul_ite, mul_zero]
  rw [← Finset.add_sum_erase S _ hs,
    ← Finset.add_sum_erase (S.erase s) _ (Finset.mem_erase.mpr ⟨hst.symm, ht⟩),
    ← Finset.add_sum_erase ((S.erase s).erase t) _
      (Finset.mem_erase.mpr ⟨htu.symm, Finset.mem_erase.mpr ⟨hsu.symm, hu⟩⟩)]
  simp only [↓reduceIte, hst.symm, hsu.symm, htu.symm]
  have hrest : (∑ j ∈ ((S.erase s).erase t).erase u,
      if j = s then rho q j (m j : ℕ) * z₃ 0
      else if j = t then rho q j (m j : ℕ) * z₃ 1
      else if j = u then rho q j (m j : ℕ) * z₃ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjs : j ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      simp [hjs, hjt, hju]
  rw [hrest, add_zero, Fin.sum_univ_three]; simp [rho_def]; ring

private lemma prod_erase_eq_of_apply_eq {α : Type*} [DecidableEq α] (f : α → ℂ)
    (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : f a = f b) :
    ∏ x ∈ s.erase a, f x = ∏ x ∈ s.erase b, f x := by
  by_cases heq : a = b
  · subst heq; rfl
  · rw [← Finset.mul_prod_erase (s.erase a) f (Finset.mem_erase.mpr ⟨Ne.symm heq, hb⟩),
      ← Finset.mul_prod_erase (s.erase b) f (Finset.mem_erase.mpr ⟨heq, ha⟩),
      Finset.erase_right_comm, hab]

private lemma sharp_coeff_sum_eq
    (hq : ∀ j, 0 < q j) {S : Finset (Fin d)} {s : Fin d} {idx : Fin 3 → Fin d}
    {l₀ : FundDom q} {wSharp : Fin d → ℂ}
    {Z₀ Z₁ Z₂ : Finset (FundDom q)}
    (hZ₀_def : Z₀ = Finset.univ.filter (fun m : FundDom q ↦ ∀ i : Fin 3, (m (idx i) : ℕ) = 0))
    (hZ₁_def : Z₁ = Finset.univ.filter
      (fun m : FundDom q ↦ ∀ i : Fin 3, (m (idx i) : ℕ) = (l₀ (idx i) : ℕ)))
    (hZ₂_def : Z₂ = Finset.univ.filter (fun l : FundDom q ↦ shiftFundDomEquiv hq l₀ l ∈ Z₀))
    (hidx0 : idx 0 = s) (hK1 : 1 ≤ Z₀.card)
    (hZ_disj : Disjoint Z₀ Z₁) (hZ₁_card : Z₁.card = Z₀.card)
    (hZ₁_sub : Z₁ ⊆ Finset.univ \ Z₀) (hZ₂_sub : Z₂ ⊆ Finset.univ \ Z₀)
    (halpha_wSharp : ∀ m : FundDom q, alpha q S wSharp m = 0 ↔ m ∈ Z₀ ∪ Z₁)
    (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ) :
    (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
      (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
        (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
          alphaPoly q S wSharp s m).coeff (2 * Z₀.card - 2)) =
    (Z₀.card : ℂ) * (rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
      (∏ m ∈ Finset.univ \ (Z₀ ∪ Z₁), alpha q S wSharp m) *
      ((∑ l ∈ Z₁,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)) +
       (∑ l ∈ Z₂,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ))) := by
  let ZSharp := Z₀ ∪ Z₁
  have hZSharp_card : ZSharp.card = 2 * Z₀.card := by
    rw [Finset.card_union_of_disjoint hZ_disj, hZ₁_card]; ring
  have hZSharp_filt : Finset.univ.filter (fun m : FundDom q ↦ alpha q S wSharp m = 0) = ZSharp := by
    ext m; simp [ZSharp, halpha_wSharp]
  have hterm_sharp : ∀ (n l : FundDom q), l ∈ Finset.univ \ Z₀ →
      (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
        (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
          alphaPoly q S wSharp s m).coeff (2 * Z₀.card - 2) =
      ((if n ∈ Z₀ ∧ l ∈ Z₁ then (1 : ℂ) else 0) +
       (if n ∈ Z₁ ∧ l ∈ Z₂ then (1 : ℂ) else 0)) *
        ((rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
          (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) *
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)) := by
    intro n l hl_not_Z₀
    have hl_notin : l ∉ Z₀ := (Finset.mem_sdiff.mp hl_not_Z₀).2
    let n' := shiftFundDomEquiv hq l n
    let M := (Finset.univ.erase n).erase n'
    have hinter_eq : M ∩ ZSharp = (ZSharp.erase n).erase n' := by
      ext m; simp [M, and_left_comm]
    have hZ₀_iff : n ∈ Z₀ → (n' ∈ ZSharp ∧ n' ≠ n ↔ l ∈ Z₁) := by
      intro hn0
      have hns : ∀ i : Fin 3, (n (idx i) : ℕ) = 0 := by
        rw [hZ₀_def] at hn0; exact (Finset.mem_filter.mp hn0).2
      refine ⟨?_, fun hl1 ↦ ?_⟩
      · rintro ⟨hn'Z, _⟩
        rcases Finset.mem_union.mp hn'Z with hn'0 | hn'1
        · exfalso; apply hl_notin
          rw [hZ₀_def] at hn'0 ⊢
          have hn's := (Finset.mem_filter.mp hn'0).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
            (shiftFundDomEquiv_coord_eq_iff hq l n (idx i)).mp ((hn's i).trans (hns i).symm)⟩
        · rw [hZ₁_def] at hn'1 ⊢
          have hn's := (Finset.mem_filter.mp hn'1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          have hi := hn's i
          rw [shiftFundDomEquiv_apply_val, hns i, zero_add,
            Nat.mod_eq_of_lt (l (idx i)).isLt] at hi
          exact hi
      · have hls : ∀ i : Fin 3, (l (idx i) : ℕ) = (l₀ (idx i) : ℕ) := by
          rw [hZ₁_def] at hl1; exact (Finset.mem_filter.mp hl1).2
        have hn'1 : n' ∈ Z₁ := by
          rw [hZ₁_def]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          rw [shiftFundDomEquiv_apply_val, hns i, zero_add, hls i,
            Nat.mod_eq_of_lt (l₀ (idx i)).isLt]
        exact ⟨Finset.mem_union_right _ hn'1,
          fun h ↦ Finset.disjoint_left.mp hZ_disj hn0 (h ▸ hn'1)⟩
    have hZ₁_iff : n ∈ Z₁ → (n' ∈ ZSharp ∧ n' ≠ n ↔ l ∈ Z₂) := by
      intro hn1
      have hns : ∀ i : Fin 3, (n (idx i) : ℕ) = (l₀ (idx i) : ℕ) := by
        rw [hZ₁_def] at hn1; exact (Finset.mem_filter.mp hn1).2
      refine ⟨?_, fun hl2 ↦ ?_⟩
      · rintro ⟨hn'Z, _⟩
        rcases Finset.mem_union.mp hn'Z with hn'0 | hn'1
        · rw [hZ₀_def] at hn'0; rw [hZ₂_def, hZ₀_def]
          have hn's := (Finset.mem_filter.mp hn'0).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
          have hi := hn's i; rw [shiftFundDomEquiv_apply_val, hns i, add_comm] at hi
          rw [shiftFundDomEquiv_apply_val]; exact hi
        · exfalso; apply hl_notin
          rw [hZ₁_def] at hn'1; rw [hZ₀_def]
          have hn's := (Finset.mem_filter.mp hn'1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
            (shiftFundDomEquiv_coord_eq_iff hq l n (idx i)).mp ((hn's i).trans (hns i).symm)⟩
      · rw [hZ₂_def, hZ₀_def] at hl2
        have hls := (Finset.mem_filter.mp (Finset.mem_filter.mp hl2).2).2
        have hn'0 : n' ∈ Z₀ := by
          rw [hZ₀_def]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          rw [shiftFundDomEquiv_apply_val, hns i, add_comm, ← shiftFundDomEquiv_apply_val]
          exact hls i
        exact ⟨Finset.mem_union_left _ hn'0,
          fun h ↦ Finset.disjoint_left.mp hZ_disj hn'0 (h ▸ hn1)⟩
    have hcoeff_case : ∀ (hnZ : n ∈ ZSharp) (hn'Z : n' ∈ ZSharp) (hn'n : n' ≠ n),
        (∏ m ∈ M, alphaPoly q S wSharp s m).coeff (2 * Z₀.card - 2) =
          (rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
            (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) := by
      intro hnZ hn'Z hn'n
      have hcard : (M ∩ ZSharp).card = 2 * Z₀.card - 2 := by
        rw [hinter_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hn'n, hn'Z⟩),
          Finset.card_erase_of_mem hnZ, hZSharp_card]; omega
      have hsdiff : M \ ZSharp = Finset.univ \ ZSharp := by
        ext m; simp only [M, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun h1 ↦ h (h1 ▸ hn'Z), fun h2 ↦ h (h2 ▸ hnZ)⟩, h⟩⟩
      have hM_inter_split : M ∩ ZSharp = (M ∩ Z₀) ∪ (M ∩ Z₁) := by
        ext m; simp [ZSharp, Finset.inter_union_distrib_left]
      have hM_disj : Disjoint (M ∩ Z₀) (M ∩ Z₁) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hZ_disj)
      have hrho0 : (∏ m ∈ M ∩ Z₀, rho q s (m s : ℕ)) = 1 :=
        Finset.prod_eq_one fun m hm ↦ by
          have hmZ₀ := (Finset.mem_inter.mp hm).2
          rw [hZ₀_def] at hmZ₀
          have hm0 := (Finset.mem_filter.mp hmZ₀).2 0
          rw [hidx0] at hm0; simp [hm0]
      have hMZ₁_card : (M ∩ Z₁).card = Z₀.card - 1 := by
        have htot : (M ∩ Z₀).card + (M ∩ Z₁).card = 2 * Z₀.card - 2 := by
          rw [← Finset.card_union_of_disjoint hM_disj, ← hM_inter_split, hcard]
        rcases Finset.mem_union.mp hnZ with hn0 | hn1
        · have hn'1 : n' ∈ Z₁ := (Finset.mem_union.mp hn'Z).resolve_left fun hn'0 ↦ by
            have hl1 : l ∈ Z₁ := (hZ₀_iff hn0).mp ⟨hn'Z, hn'n⟩
            rw [hZ₀_def] at hn0; rw [hZ₁_def] at hl1
            have hns := (Finset.mem_filter.mp hn0).2
            have hls := (Finset.mem_filter.mp hl1).2
            have hn'1 : n' ∈ Z₁ := by
              rw [hZ₁_def]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
              rw [shiftFundDomEquiv_apply_val, hns i, hls i, zero_add]
              exact Nat.mod_eq_of_lt (l₀ (idx i)).isLt
            exact Finset.disjoint_left.mp hZ_disj hn'0 hn'1
          have hMZ₀ : M ∩ Z₀ = Z₀.erase n := by
            ext m; simp only [M, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ ⟨h.1.2, h.2⟩,
              fun h ↦ ⟨⟨fun h1 ↦ Finset.disjoint_left.mp hZ_disj h.2 (h1 ▸ hn'1), h.1⟩, h.2⟩⟩
          rw [hMZ₀, Finset.card_erase_of_mem hn0] at htot
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK1) with ⟨k, hk⟩
          rw [hk] at htot ⊢; omega
        · have hn'0 : n' ∈ Z₀ := (Finset.mem_union.mp hn'Z).resolve_right fun hn'1 ↦ by
            rw [hZ₁_def] at hn'1 hn1
            have hn's := (Finset.mem_filter.mp hn'1).2
            have hns := (Finset.mem_filter.mp hn1).2
            apply hl_notin; rw [hZ₀_def]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
              (shiftFundDomEquiv_coord_eq_iff hq l n (idx i)).mp ((hn's i).trans (hns i).symm)⟩
          have hMZ₀ : M ∩ Z₀ = Z₀.erase n' := by
            ext m; simp only [M, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
              fun h ↦ ⟨⟨h.1, fun h2 ↦ Finset.disjoint_left.mp hZ_disj (h2 ▸ h.2) hn1⟩, h.2⟩⟩
          rw [hMZ₀, Finset.card_erase_of_mem hn'0] at htot
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK1) with ⟨k, hk⟩
          rw [hk] at htot ⊢; omega
      have hrho1 : (∏ m ∈ M ∩ Z₁, rho q s (m s : ℕ)) = rho q s (l₀ s : ℕ) ^ (Z₀.card - 1) := by
        calc
          _ = ∏ _m ∈ M ∩ Z₁, rho q s (l₀ s : ℕ) := Finset.prod_congr rfl fun m hm ↦ by
            have hmZ₁ := (Finset.mem_inter.mp hm).2
            rw [hZ₁_def] at hmZ₁
            have hm0 := (Finset.mem_filter.mp hmZ₁).2 0
            rw [hidx0] at hm0; rw [hm0]
          _ = rho q s (l₀ s : ℕ) ^ (M ∩ Z₁).card := Finset.prod_const _
          _ = rho q s (l₀ s : ℕ) ^ (Z₀.card - 1) := by rw [hMZ₁_card]
      have hc := coeff_prod_alphaPoly_eq S wSharp s M
      rw [hZSharp_filt, hcard, hM_inter_split, Finset.prod_union hM_disj, hrho0, one_mul,
        hrho1, hsdiff] at hc; exact hc
    by_cases hn0 : n ∈ Z₀
    · have hn1 : n ∉ Z₁ := Finset.disjoint_left.mp hZ_disj hn0
      simp only [hn0, hn1, true_and, false_and, ↓reduceIte, add_zero]
      split_ifs with hl1
      · obtain ⟨hn'Z, hn'n⟩ := (hZ₀_iff hn0).mpr hl1
        rw [hcoeff_case (Finset.mem_union_left _ hn0) hn'Z hn'n, one_mul]; ring
      · have hnot : ¬ (n' ∈ ZSharp ∧ n' ≠ n) := fun h ↦ hl1 ((hZ₀_iff hn0).mp h)
        have hge : 2 * Z₀.card - 1 ≤ (M ∩ ZSharp).card := by
          have hnZ : n ∈ ZSharp := Finset.mem_union_left _ hn0
          have hn'_in : n' ∉ ZSharp.erase n := fun h ↦
            hnot ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩
          rw [hinter_eq, Finset.erase_eq_of_notMem hn'_in,
            Finset.card_erase_of_mem hnZ, hZSharp_card]
        rw [coeff_prod_alphaPoly_eq_zero_of_lt S wSharp s M (r := 2 * Z₀.card - 2) (by
          rw [hZSharp_filt]; omega), mul_zero, zero_mul]
    · by_cases hn1 : n ∈ Z₁
      · simp only [hn0, hn1, false_and, true_and, ↓reduceIte, zero_add]
        split_ifs with hl2
        · obtain ⟨hn'Z, hn'n⟩ := (hZ₁_iff hn1).mpr hl2
          rw [hcoeff_case (Finset.mem_union_right _ hn1) hn'Z hn'n, one_mul]; ring
        · have hnot : ¬ (n' ∈ ZSharp ∧ n' ≠ n) := fun h ↦ hl2 ((hZ₁_iff hn1).mp h)
          have hge : 2 * Z₀.card - 1 ≤ (M ∩ ZSharp).card := by
            have hnZ : n ∈ ZSharp := Finset.mem_union_right _ hn1
            have hn'_in : n' ∉ ZSharp.erase n := fun h ↦
              hnot ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩
            rw [hinter_eq, Finset.erase_eq_of_notMem hn'_in,
              Finset.card_erase_of_mem hnZ, hZSharp_card]
          rw [coeff_prod_alphaPoly_eq_zero_of_lt S wSharp s M (r := 2 * Z₀.card - 2) (by
            rw [hZSharp_filt]; omega), mul_zero, zero_mul]
      · simp only [hn0, hn1, false_and, ↓reduceIte, add_zero, zero_mul]
        have hn_not : n ∉ ZSharp := by simp [ZSharp, hn0, hn1]
        have hge : 2 * Z₀.card - 1 ≤ (M ∩ ZSharp).card := by
          rw [hinter_eq, Finset.erase_eq_of_notMem hn_not]
          by_cases hn'Z : n' ∈ ZSharp
          · rw [Finset.card_erase_of_mem hn'Z, hZSharp_card]
          · rw [Finset.erase_eq_of_notMem hn'Z, hZSharp_card]; omega
        rw [coeff_prod_alphaPoly_eq_zero_of_lt S wSharp s M (r := 2 * Z₀.card - 2) (by
          rw [hZSharp_filt]; omega), mul_zero]
  rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun l hl ↦ hterm_sharp n l hl]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hpart : ∀ (Nset Lset : Finset (FundDom q)) (hN : Nset.card = Z₀.card)
      (hL : Lset ⊆ Finset.univ \ Z₀),
      (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
        (if n ∈ Nset ∧ l ∈ Lset then (1 : ℂ) else 0) *
          ((rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
            (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) *
            (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ))) =
      (Z₀.card : ℂ) * (rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
        (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) *
        (∑ l ∈ Lset,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)) := by
    intro Nset Lset hN hL
    have hite : ∀ (n l : FundDom q),
        (if n ∈ Nset ∧ l ∈ Lset then (1 : ℂ) else 0) =
          (if n ∈ Nset then 1 else 0) * (if l ∈ Lset then 1 else 0) := by
      intro n l; by_cases hn : n ∈ Nset <;> by_cases hl : l ∈ Lset <;> simp [hn, hl]
    simp_rw [hite, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hN, nsmul_eq_mul, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hL,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hpart Z₀ Z₁ rfl hZ₁_sub, hpart Z₁ Z₂ hZ₁_card hZ₂_sub, mul_add]

/-- Theorem `\ref{thmferst}`: if `V₀, Y₀` are real `Γ`-periodic potentials that are generalized
partially Fermi isospectral with respect to `(S, λ₁, λ₂)`, `#S ≥ 3`, and `s, t ∈ S` are distinct,
then `(s, t)`-separability of `V₀` implies `(s, t)`-separability of `Y₀`. -/
theorem isPairSeparable_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V₀ Y₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀) (hY : IsLatticePeriodic q Y₀)
    {S : Finset (Fin d)} (hS3 : 3 ≤ S.card) {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2)
    {s t : Fin d} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hsep : IsPairSeparable s t (fun n ↦ (V₀ n : ℂ))) :
    IsPairSeparable s t (fun n ↦ (Y₀ n : ℂ)) := by
  have hS2 : 2 ≤ S.card := by omega
  have hpoly_all := fourier_sq_poly_eq_of_isGenPartialFermiIsospectral hq hq_cop hS2 hiso
  have h0_eq := shifted_dftCoeff_zero_normSq_eq hq hq_cop hS2 hiso
  have hsub_ne : (S \ {s, t}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hinter : ({s, t} ∩ S).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_insert_le s {t})
    omega
  obtain ⟨u, hu_mem⟩ := hsub_ne
  rcases Finset.mem_sdiff.mp hu_mem with ⟨hu, hu_not⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
  have hsu : s ≠ u := Ne.symm hu_not.1; have htu : t ≠ u := Ne.symm hu_not.2
  let idx : Fin 3 → Fin d := ![s, t, u]
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx]
  let q₃ : Fin 3 → ℕ := fun i ↦ q (idx i)
  have hq₃_cop : Pairwise (fun i j ↦ Nat.Coprime (q₃ i) (q₃ j)) :=
    fun i j hij ↦ hq_cop (hidx_inj.ne hij)
  let Z₀ : Finset (FundDom q) :=
    Finset.univ.filter (fun m : FundDom q ↦ ∀ i : Fin 3, (m (idx i) : ℕ) = 0)
  have h0_in_Z₀ : zeroFundDom hq ∈ Z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by simp⟩
  have hK1 : 1 ≤ Z₀.card := Finset.Nonempty.card_pos ⟨zeroFundDom hq, h0_in_Z₀⟩
  have hZ₀_sq_eq :
      (∑ l ∈ Z₀,
        (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ)) =
      (∑ l ∈ Z₀,
        (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ)) := by
    by_cases hK_eq1 : Z₀.card = 1
    · obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hK_eq1
      have h0m : zeroFundDom hq = m₀ := Finset.mem_singleton.mp (hm₀ ▸ h0_in_Z₀)
      rw [hm₀, Finset.sum_singleton, Finset.sum_singleton, ← h0m, fundDomToInt_zeroFundDom]
      exact congrArg Complex.ofReal h0_eq
    · have hK2 : 2 ≤ Z₀.card := by omega
      obtain ⟨z₃Star, hz₃_sum, hz₃_ne⟩ :=
        rootsOfUnity.exists_sum_eq_zero_forall_sum_exp_mul_ne_zero hq₃_cop
      let wStar : Fin d → ℂ := liftThreeCoord s t u z₃Star
      have halpha_wStar : ∀ m : FundDom q, alpha q S wStar m = 0 ↔ m ∈ Z₀ := by
        intro m; rw [alpha_liftThreeCoord hs ht hu hst hsu htu, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        refine ⟨fun h0 ↦ ?_, fun hall ↦ ?_⟩
        · by_contra hnot
          exact hz₃_ne (fun i ↦ (m (idx i) : ℕ)) (fun i ↦ (m (idx i)).isLt) hnot h0
        · have hall' : ∀ i : Fin 3, (m (![s, t, u] i) : ℕ) = 0 := hall
          have h1 : ∀ i : Fin 3,
              Complex.exp (2 * ↑Real.pi * Complex.I *
                ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) = 1 :=
            fun i ↦ by simp [hall' i]
          have hsum1 : (∑ i : Fin 3,
              Complex.exp (2 * ↑Real.pi * Complex.I *
                ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) * z₃Star i) =
              ∑ i : Fin 3, z₃Star i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, one_mul]
          rw [hsum1]; exact hz₃_sum
      have hpoly_x :
          (∑ n : FundDom q, ∑ l : FundDom q,
            C (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
              ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
                alphaPoly q S wStar s m) =
          (∑ n : FundDom q, ∑ l : FundDom q,
            C (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
              ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
                alphaPoly q S wStar s m) :=
        eq_of_infinite_exp_real_eval_eq _ _ fun r ↦ by
          simp only [eval_sum_eq, eval_mul, eval_C, eval_prod, eval_alphaPoly S wStar hs]
          have hupd : Function.update wStar s (wStar s + ((Real.exp r : ℝ) : ℂ)) =
              liftThreeCoord s t u ![z₃Star 0 + ((Real.exp r : ℝ) : ℂ), z₃Star 1, z₃Star 2] := by
            ext j
            by_cases hjs : j = s <;> by_cases hjt : j = t <;> by_cases hju : j = u <;>
              simp [wStar, liftThreeCoord, hjs, hjt, hju, hst.symm, hsu.symm, htu.symm]
          rw [hupd]
          have hall := hpoly_all
            (liftThreeCoord s t u ![z₃Star 0 + ((Real.exp r : ℝ) : ℂ), z₃Star 1, z₃Star 2])
          simp_rw [← alpha_apply, ← shiftFundDomEquiv_apply] at hall
          exact hall
      have hcoeff_x := congrArg (fun P : Polynomial ℂ ↦ P.coeff (Z₀.card - 2)) hpoly_x
      simp only [coeff_sum_eq, coeff_C_mul] at hcoeff_x
      have hZ_filt : Finset.univ.filter (fun m : FundDom q ↦ alpha q S wStar m = 0) = Z₀ := by
        ext m; simp [halpha_wStar]
      have hterm : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ) (n l : FundDom q),
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alphaPoly q S wStar s m).coeff (Z₀.card - 2) =
          if n ∈ Z₀ ∧ l ∈ Z₀.erase (zeroFundDom hq) then
            (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) *
              (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)
          else 0 := by
        intro W₀ lam n l
        let M := (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n)
        have hinter_eq : M ∩ Z₀ = (Z₀.erase n).erase (shiftFundDomEquiv hq l n) := by
          ext m; simp [M, and_left_comm]
        split_ifs with hcond
        · obtain ⟨hnZ, hlZ⟩ := hcond
          have hl0 : l ≠ zeroFundDom hq := (Finset.mem_erase.mp hlZ).1
          have hns := (Finset.mem_filter.mp hnZ).2
          have hls := (Finset.mem_filter.mp (Finset.mem_erase.mp hlZ).2).2
          have hn'_ne : shiftFundDomEquiv hq l n ≠ n :=
            fun h ↦ hl0 ((shiftFundDomEquiv_eq_self_iff hq l n).mp h)
          have hn'_Z : shiftFundDomEquiv hq l n ∈ Z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i ↦ by rw [shiftFundDomEquiv_apply_val]; simp [hns i, hls i]⟩
          have hcard : (M ∩ Z₀).card = Z₀.card - 2 := by
            rw [hinter_eq, Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨hn'_ne, hn'_Z⟩), Finset.card_erase_of_mem hnZ]; omega
          have hsdiff : M \ Z₀ = Finset.univ \ Z₀ := by
            ext m; simp only [M, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun h1 ↦ h (h1 ▸ hn'_Z), fun h2 ↦ h (h2 ▸ hnZ)⟩, h⟩⟩
          have hrho1 : (∏ m ∈ M ∩ Z₀, rho q s (m s : ℕ)) = 1 := Finset.prod_eq_one fun m hm ↦ by
            have hm0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2 0
            simp [idx] at hm0; simp [hm0]
          have hc := coeff_prod_alphaPoly_eq S wStar s M
          rw [hZ_filt, hcard, hrho1, one_mul, hsdiff] at hc; rw [hc, mul_comm]
        · have hge : Z₀.card - 1 ≤ (M ∩ Z₀).card := by
            rw [hinter_eq]; by_cases hnZ : n ∈ Z₀
            · by_cases hn'_in : shiftFundDomEquiv hq l n ∈ Z₀.erase n
              · exfalso; apply hcond; refine ⟨hnZ, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
                · exact fun hl0 ↦ (Finset.mem_erase.mp hn'_in).1
                    ((shiftFundDomEquiv_eq_self_iff hq l n).mpr hl0)
                · have hns := (Finset.mem_filter.mp hnZ).2
                  have hn's := (Finset.mem_filter.mp (Finset.mem_erase.mp hn'_in).2).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
                    (shiftFundDomEquiv_coord_eq_iff hq l n (idx i)).mp
                      ((hn's i).trans (hns i).symm)⟩
              · rw [Finset.erase_eq_of_notMem hn'_in, Finset.card_erase_of_mem hnZ]
            · rw [Finset.erase_eq_of_notMem hnZ]; by_cases hn'_Z : shiftFundDomEquiv hq l n ∈ Z₀
              · rw [Finset.card_erase_of_mem hn'_Z]
              · rw [Finset.erase_eq_of_notMem hn'_Z]; omega
          rw [coeff_prod_alphaPoly_eq_zero_of_lt S wStar s M (r := Z₀.card - 2) (by
            rw [hZ_filt]; omega), mul_zero]
      simp_rw [hterm] at hcoeff_x
      have hrearr : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
          (∑ n : FundDom q, ∑ l : FundDom q,
            if n ∈ Z₀ ∧ l ∈ Z₀.erase (zeroFundDom hq) then
              (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)
            else 0) =
          (Z₀.card : ℂ) * (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) *
            ∑ l ∈ Z₀.erase (zeroFundDom hq),
              (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) := by
        intro W₀ lam; rw [Finset.sum_comm]
        have hinner : ∀ l : FundDom q,
            (∑ n : FundDom q, if n ∈ Z₀ ∧ l ∈ Z₀.erase (zeroFundDom hq) then
              (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)
            else 0) =
            if l ∈ Z₀.erase (zeroFundDom hq) then
              (Z₀.card : ℂ) * (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)
            else 0 := by
          intro l; split_ifs with hl
          · simp only [hl, and_true, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
          · simp [hl]
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.mul_sum]
      rw [hrearr V₀ lam1, hrearr Y₀ lam2] at hcoeff_x
      have hK0 : (Z₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK1)
      have hC0 : (∏ m ∈ Finset.univ \ Z₀, alpha q S wStar m) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦
          (Finset.mem_sdiff.mp hm).2 ((halpha_wStar m).mp h0)
      have herase_eq := mul_left_cancel₀ (mul_ne_zero hK0 hC0) hcoeff_x
      rw [← Finset.add_sum_erase Z₀ _ h0_in_Z₀, ← Finset.add_sum_erase Z₀ _ h0_in_Z₀,
        fundDomToInt_zeroFundDom, congrArg Complex.ofReal h0_eq, herase_eq]
  have hnonZ₀_eq : ∀ z₃ : Fin 3 → ℂ,
      (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
        (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
            alpha q S (liftThreeCoord s t u z₃) m)) =
      (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
        (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
            alpha q S (liftThreeCoord s t u z₃) m)) := by
    intro z₃
    have hall := hpoly_all (liftThreeCoord s t u z₃)
    simp_rw [← alpha_apply, ← shiftFundDomEquiv_apply] at hall
    have hsplit : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
        (∑ n : FundDom q, ∑ l : FundDom q,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alpha q S (liftThreeCoord s t u z₃) m)) =
        (∑ n : FundDom q, ∑ l ∈ Z₀,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alpha q S (liftThreeCoord s t u z₃) m)) +
        (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alpha q S (liftThreeCoord s t u z₃) m)) := by
      intro W₀ lam; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Z₀)]
    have hZ₀_part :
        (∑ n : FundDom q, ∑ l ∈ Z₀,
          (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alpha q S (liftThreeCoord s t u z₃) m)) =
        (∑ n : FundDom q, ∑ l ∈ Z₀,
          (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
              alpha q S (liftThreeCoord s t u z₃) m)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.add_sum_erase Z₀ _ h0_in_Z₀, ← Finset.add_sum_erase Z₀ _ h0_in_Z₀]
      have h0_eqC :
          (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) 0) : ℂ) =
            (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) 0) : ℂ) :=
        congrArg Complex.ofReal h0_eq
      congr 1
      · rw [fundDomToInt_zeroFundDom, h0_eqC]
      · by_cases herase_empty : Z₀.erase (zeroFundDom hq) = ∅
        · simp [herase_empty]
        · obtain ⟨l₁, hl₁⟩ := Finset.nonempty_iff_ne_empty.mpr herase_empty
          have hfactor_eq : ∀ l ∈ Z₀.erase (zeroFundDom hq),
              (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
                alpha q S (liftThreeCoord s t u z₃) m) =
              (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l₁ n),
                alpha q S (liftThreeCoord s t u z₃) m) := by
            intro l hl
            have hl0 : l ≠ zeroFundDom hq := (Finset.mem_erase.mp hl).1
            have hl₁0 : l₁ ≠ zeroFundDom hq := (Finset.mem_erase.mp hl₁).1
            refine prod_erase_eq_of_apply_eq _ (Finset.univ.erase n)
              (Finset.mem_erase.mpr ⟨fun h ↦ hl0 ((shiftFundDomEquiv_eq_self_iff hq l n).mp h),
                Finset.mem_univ _⟩)
              (Finset.mem_erase.mpr ⟨fun h ↦ hl₁0 ((shiftFundDomEquiv_eq_self_iff hq l₁ n).mp h),
                Finset.mem_univ _⟩) ?_
            have hls := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
            have hl₁s := (Finset.mem_filter.mp (Finset.mem_erase.mp hl₁).2).2
            simp only [alpha_liftThreeCoord hs ht hu hst hsu htu]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [shiftFundDomEquiv_apply_val, shiftFundDomEquiv_apply_val, hls i, hl₁s i]
          have hcongr : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
              (∑ l ∈ Z₀.erase (zeroFundDom hq),
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
                  (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
                    alpha q S (liftThreeCoord s t u z₃) m)) =
              (∑ l ∈ Z₀.erase (zeroFundDom hq),
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ)) *
                (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l₁ n),
                  alpha q S (liftThreeCoord s t u z₃) m) := fun W₀ lam ↦ by
            rw [Finset.sum_congr rfl fun l hl ↦ by rw [hfactor_eq l hl], ← Finset.sum_mul]
          rw [hcongr V₀ lam1, hcongr Y₀ lam2]
          congr 1
          have hZ := hZ₀_sq_eq
          rw [← Finset.add_sum_erase Z₀ _ h0_in_Z₀, ← Finset.add_sum_erase Z₀ _ h0_in_Z₀,
            fundDomToInt_zeroFundDom, h0_eqC] at hZ
          exact add_left_cancel hZ
    rw [hsplit V₀ lam1, hsplit Y₀ lam2, hZ₀_part] at hall; exact add_left_cancel hall
  rw [isPairSeparable_iff_dftCoeff_eq_zero_of_ne hq hY.ofReal]
  intro l₀ hl₀s hl₀t
  let a : Fin 3 → ℂ := fun i ↦
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l₀ (idx i) : ℕ) / ↑(q₃ i))
  let z₃Sharp : Fin 3 → ℂ := rootsOfUnity.threeRowCofactor a
  let wSharp : Fin d → ℂ := liftThreeCoord s t u z₃Sharp
  let Z₁ : Finset (FundDom q) :=
    Finset.univ.filter (fun m : FundDom q ↦ ∀ i : Fin 3, (m (idx i) : ℕ) = (l₀ (idx i) : ℕ))
  have hZ_disj : Disjoint Z₀ Z₁ := by
    rw [Finset.disjoint_filter]
    intro m _ h0 h1
    have h0s : (m (![s, t, u] 0) : ℕ) = 0 := h0 0
    have h1s : (m (![s, t, u] 0) : ℕ) = (l₀ (![s, t, u] 0) : ℕ) := h1 0
    exact hl₀s (h0s.symm.trans h1s).symm
  have hZ₁_card : Z₁.card = Z₀.card := by
    symm; refine Finset.card_bij (fun m _ ↦ shiftFundDomEquiv hq l₀ m) ?_ ?_ ?_
    · intro m hm; have hms := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      rw [shiftFundDomEquiv_apply_val, hms i, zero_add, Nat.mod_eq_of_lt (l₀ (idx i)).isLt]
    · intro m₁ _ m₂ _ h; exact (shiftFundDomEquiv hq l₀).injective h
    · intro m' hm'
      refine ⟨(shiftFundDomEquiv hq l₀).symm m',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
        (shiftFundDomEquiv hq l₀).apply_symm_apply m'⟩
      have hm's := (Finset.mem_filter.mp hm').2
      have heq := congrArg (fun x : FundDom q ↦ (x (idx i) : ℕ))
        ((shiftFundDomEquiv hq l₀).apply_symm_apply m')
      rw [hm's i, shiftFundDomEquiv_apply_val hq, add_comm,
        ← shiftFundDomEquiv_apply_val hq] at heq
      exact (shiftFundDomEquiv_coord_eq_iff hq ((shiftFundDomEquiv hq l₀).symm m') l₀
        (idx i)).mp heq
  let ZSharp : Finset (FundDom q) := Z₀ ∪ Z₁
  have halpha_wSharp : ∀ m : FundDom q, alpha q S wSharp m = 0 ↔ m ∈ ZSharp := by
    intro m; rw [alpha_liftThreeCoord hs ht hu hst hsu htu]
    simp only [ZSharp, Finset.mem_union, Z₀, Z₁, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · by_cases hm0 : ∀ i : Fin 3, (m (idx i) : ℕ) = 0
      · exact Or.inl hm0
      · right; by_contra hm1
        refine rootsOfUnity.sum_exp_mul_threeRowCofactor_ne_zero hq₃_cop
          (fun i ↦ (l₀ (idx i)).isLt) (fun i ↦ (m (idx i)).isLt) hl₀s hl₀t hm0
          (fun heq ↦ hm1 fun i ↦ congrFun heq i) h0
    · rintro (hm0 | hm1)
      · have hm0' : ∀ i : Fin 3, (m (![s, t, u] i) : ℕ) = 0 := hm0
        have h1 : ∀ i : Fin 3,
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) = 1 :=
          fun i ↦ by simp [hm0' i]
        have hsum1 : (∑ i : Fin 3,
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) * z₃Sharp i) =
            ∑ i : Fin 3, z₃Sharp i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, one_mul]
        rw [hsum1]; exact rootsOfUnity.sum_threeRowCofactor a
      · have hm1' : ∀ i : Fin 3, (m (![s, t, u] i) : ℕ) = (l₀ (![s, t, u] i) : ℕ) := hm1
        have ha_eq : ∀ i : Fin 3,
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) = a i :=
          fun i ↦ by simp [a, q₃, idx, hm1' i]
        have hsum_a : (∑ i : Fin 3,
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(m (![s, t, u] i) : ℕ) / ↑(q (![s, t, u] i))) * z₃Sharp i) =
            ∑ i : Fin 3, a i * z₃Sharp i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ha_eq i]
        rw [hsum_a]; exact rootsOfUnity.sum_mul_threeRowCofactor a
  have hpoly_sharp :
      (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
        C (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
          ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
            alphaPoly q S wSharp s m) =
      (∑ n : FundDom q, ∑ l ∈ Finset.univ \ Z₀,
        C (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
          ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n),
            alphaPoly q S wSharp s m) :=
    eq_of_infinite_exp_real_eval_eq _ _ fun r ↦ by
      simp only [eval_sum_eq, eval_mul, eval_C, eval_prod, eval_alphaPoly S wSharp hs]
      have hupd : Function.update wSharp s (wSharp s + ((Real.exp r : ℝ) : ℂ)) =
          liftThreeCoord s t u ![z₃Sharp 0 + ((Real.exp r : ℝ) : ℂ), z₃Sharp 1, z₃Sharp 2] := by
        ext j
        by_cases hjs : j = s <;> by_cases hjt : j = t <;> by_cases hju : j = u <;>
          simp [wSharp, liftThreeCoord, hjs, hjt, hju, hst.symm, hsu.symm, htu.symm]
      rw [hupd]
      exact hnonZ₀_eq ![z₃Sharp 0 + ((Real.exp r : ℝ) : ℂ), z₃Sharp 1, z₃Sharp 2]
  have hcoeff_sharp := congrArg (fun P : Polynomial ℂ ↦ P.coeff (2 * Z₀.card - 2)) hpoly_sharp
  simp only [coeff_sum_eq, coeff_C_mul] at hcoeff_sharp
  let Z₂ : Finset (FundDom q) :=
    Finset.univ.filter (fun l : FundDom q ↦ shiftFundDomEquiv hq l₀ l ∈ Z₀)
  have hZ₁_sub : Z₁ ⊆ Finset.univ \ Z₀ := fun l hl ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hZ_disj.symm hl⟩
  have hZ₂_sub : Z₂ ⊆ Finset.univ \ Z₀ := fun l hl ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hl0 ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2 0
      have hls := (Finset.mem_filter.mp hl0).2 0
      rw [shiftFundDomEquiv_apply_val, hls, zero_add, Nat.mod_eq_of_lt (l₀ (idx 0)).isLt] at h1
      exact hl₀s (by simpa [idx] using h1)⟩
  have hlhs := sharp_coeff_sum_eq hq rfl rfl rfl rfl hK1 hZ_disj hZ₁_card hZ₁_sub hZ₂_sub
    halpha_wSharp V₀ lam1
  have hrhs := sharp_coeff_sum_eq hq rfl rfl rfl rfl hK1 hZ_disj hZ₁_card hZ₁_sub hZ₂_sub
    halpha_wSharp Y₀ lam2
  have hcoeff_sharp' :
      (Z₀.card : ℂ) * (rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
        (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) *
        ((∑ l ∈ Z₁,
            (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ)) +
         (∑ l ∈ Z₂,
            (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ))) =
      (Z₀.card : ℂ) * (rho q s (l₀ s : ℕ) ^ (Z₀.card - 1)) *
        (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) *
        ((∑ l ∈ Z₁,
            (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ)) +
         (∑ l ∈ Z₂,
            (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ))) :=
    hlhs.symm.trans (hcoeff_sharp.trans hrhs)
  have hK0 : (Z₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK1)
  have hrho0 : rho q s (l₀ s : ℕ) ^ (Z₀.card - 1) ≠ 0 := pow_ne_zero _ (rho_ne_zero q s _)
  have hC0 : (∏ m ∈ Finset.univ \ ZSharp, alpha q S wSharp m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ (Finset.mem_sdiff.mp hm).2 ((halpha_wSharp m).mp h0)
  have hsum_eq := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hK0 hrho0) hC0) hcoeff_sharp'
  have hsep_dft := (isPairSeparable_iff_dftCoeff_eq_zero_of_ne hq hV.ofReal).mp hsep
  have hV_zero :
      ((∑ l ∈ Z₁,
          (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ)) +
       (∑ l ∈ Z₂,
          (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ))) = 0 := by
    have hz1 : ∀ l ∈ Z₁,
        dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l) = 0 := by
      intro l hl; have hls := (Finset.mem_filter.mp hl).2
      have hs_eq : (l s : ℕ) = (l₀ s : ℕ) := by simpa [idx] using hls 0
      have ht_eq : (l t : ℕ) = (l₀ t : ℕ) := by simpa [idx] using hls 1
      have hl0 : l ≠ zeroFundDom hq := fun h ↦ hl₀s (by simpa [h] using hs_eq.symm)
      rw [dftCoeff_sub_const_eq_of_ne_zero hq _ lam1 hl0]
      exact hsep_dft l (hs_eq ▸ hl₀s) (ht_eq ▸ hl₀t)
    have hz2 : ∀ l ∈ Z₂,
        dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l) = 0 := by
      intro l hl; have hls := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2
      have hs0 := hls 0; have ht0 := hls 1
      simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 ht0
      have hls_ne : (l s : ℕ) ≠ 0 := fun h0 ↦ hl₀s (by
        rw [shiftFundDomEquiv_apply_val, h0, zero_add, Nat.mod_eq_of_lt (l₀ s).isLt] at hs0
        exact hs0)
      have hlt_ne : (l t : ℕ) ≠ 0 := fun h0 ↦ hl₀t (by
        rw [shiftFundDomEquiv_apply_val, h0, zero_add, Nat.mod_eq_of_lt (l₀ t).isLt] at ht0
        exact ht0)
      have hl0 : l ≠ zeroFundDom hq := fun h ↦ hls_ne (by simp [h])
      rw [dftCoeff_sub_const_eq_of_ne_zero hq _ lam1 hl0]; exact hsep_dft l hls_ne hlt_ne
    rw [Finset.sum_eq_zero fun l hl ↦ by simp [hz1 l hl],
      Finset.sum_eq_zero fun l hl ↦ by simp [hz2 l hl], add_zero]
  rw [hV_zero] at hsum_eq
  have hY_real :
      (∑ l ∈ Z₁, Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l))) +
      (∑ l ∈ Z₂, Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l))) = 0 := by
    have hcast : (((∑ l ∈ Z₁,
          Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l))) +
        (∑ l ∈ Z₂,
          Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l))) : ℝ) : ℂ) =
        0 := by
      push_cast; exact hsum_eq.symm
    exact Complex.ofReal_injective hcast
  have hZ₁_real_zero :
      ∑ l ∈ Z₁, Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) = 0 := by
    linarith [Finset.sum_nonneg (s := Z₁) fun l _ ↦
        Complex.normSq_nonneg (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)),
      Finset.sum_nonneg (s := Z₂) fun l _ ↦
        Complex.normSq_nonneg (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l))]
  have hl₀_mem : l₀ ∈ Z₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩
  have hnorm_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ Complex.normSq_nonneg _).mp hZ₁_real_zero l₀ hl₀_mem
  have hdft_sub_zero : dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l₀) = 0 :=
    Complex.normSq_eq_zero.mp hnorm_zero
  rwa [dftCoeff_sub_const_eq_of_ne_zero hq _ lam2 (fun h ↦ hl₀s (by simp [h]))] at hdft_sub_zero

/-! ### 4. Block-Separability and Complete-Separability Transfer -/

/-- Theorem `\ref{theofer1}`: `(d₁, ..., dᵣ)`-separability is preserved under generalized partial
Fermi isospectrality across every pair of coordinates in distinct blocks. -/
theorem isBlockSeparable_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    {V₀ Y₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀) (hY : IsLatticePeriodic q Y₀)
    (hsep : IsBlockSeparable hb (fun n ↦ (V₀ n : ℂ)))
    (hpair : ∀ (i m : Fin r), i < m →
      ∀ (ks : Fin (b i)) (kt : Fin (b m)),
        ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)),
          blockIndex hb i ks ∈ S ∧ blockIndex hb m kt ∈ S ∧ 3 ≤ S.card ∧
          IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2) :
    IsBlockSeparable hb (fun n ↦ (Y₀ n : ℂ)) := by
  rw [isBlockSeparable_iff_pairwise_isPairSeparable hq hb hr hY.ofReal]
  have hV_pair := (isBlockSeparable_iff_pairwise_isPairSeparable hq hb hr hV.ofReal).mp hsep
  intro i m him ks kt
  obtain ⟨lam1, lam2, S, hs, ht, hS3, hiso⟩ := hpair i m him ks kt
  exact isPairSeparable_of_isGenPartialFermiIsospectral hq hq_cop hV hY hS3 hiso hs ht
    (blockIndex_lt_of_block_lt hb him ks kt).ne (hV_pair i m him ks kt)

/-- Unnamed Theorem (line 492): `(d₁, ..., d_{r-1}) ⊕ dᵣ`-separability is preserved under
generalized partial Fermi isospectrality across every pair of coordinates in distinct blocks
`i < m < r - 1`. -/
theorem isWeakBlockSeparable_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 3 ≤ r)
    {V₀ Y₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀) (hY : IsLatticePeriodic q Y₀)
    (hsep : IsWeakBlockSeparable hb (by omega : 2 ≤ r) (fun n ↦ (V₀ n : ℂ)))
    (hpair : ∀ (i m : Fin (r - 1)), i < m →
      ∀ (ks : Fin (b ⟨i, by omega⟩)) (kt : Fin (b ⟨m, by omega⟩)),
        ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)),
          blockIndex hb ⟨i, by omega⟩ ks ∈ S ∧ blockIndex hb ⟨m, by omega⟩ kt ∈ S ∧
          3 ≤ S.card ∧
          IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2) :
    IsWeakBlockSeparable hb (by omega : 2 ≤ r) (fun n ↦ (Y₀ n : ℂ)) := by
  rw [isWeakBlockSeparable_iff_pairwise_isPairSeparable hq hb (by omega : 2 ≤ r) hY.ofReal]
  have hV_pair :=
    (isWeakBlockSeparable_iff_pairwise_isPairSeparable hq hb (by omega : 2 ≤ r) hV.ofReal).mp hsep
  intro i m him ks kt
  obtain ⟨lam1, lam2, S, hs, ht, hS3, hiso⟩ := hpair i m him ks kt
  exact isPairSeparable_of_isGenPartialFermiIsospectral hq hq_cop hV hY hS3 hiso hs ht
    (blockIndex_lt_of_block_lt hb (show (⟨i, by omega⟩ : Fin r) < ⟨m, by omega⟩ from him) ks kt).ne
    (hV_pair i m him ks kt)

private lemma blockIndex_ones_eq (hb : ∑ _ : Fin d, (1 : ℕ) = d) (j : Fin d) (k : Fin 1) :
    blockIndex hb j k = j := by
  ext; rw [blockIndex_apply, Fin.fin_one_eq_zero k, Fin.val_zero, add_zero, blockStart_def]
  have hfilt : Finset.univ.filter (· < j) = Finset.Iio j := by ext x; simp
  simp [hfilt]

/-- Equivalence between `(1, ..., 1)`-block separability and additive coordinate separability
`V(n) = ∑_{j=1}^d V_j(n_j)`. -/
theorem isBlockSeparable_ones_iff_sum_univ (V : (Fin d → ℤ) → ℂ) :
    IsBlockSeparable (b := fun _ : Fin d ↦ 1) (by simp : ∑ _ : Fin d, 1 = d) V ↔
      ∃ V₁ : Fin d → ℤ → ℂ, ∀ n : Fin d → ℤ, V n = ∑ j : Fin d, V₁ j (n j) := by
  have hb : ∑ _ : Fin d, (1 : ℕ) = d := by simp
  rw [isBlockSeparable_def]
  refine ⟨fun ⟨Vblk, hVblk⟩ ↦ ⟨fun j x ↦ Vblk j (fun _ ↦ x), fun n ↦ ?_⟩,
    fun ⟨V₁, hV₁⟩ ↦ ⟨fun j u ↦ V₁ j (u ⟨0, zero_lt_one⟩), fun n ↦ ?_⟩⟩
  · rw [hVblk n]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (Vblk j) <| funext fun k ↦ ?_
    simp [blockSlice_apply, blockIndex_ones_eq hb]
  · rw [hV₁ n]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (V₁ j) ?_
    simp [blockSlice_apply, blockIndex_ones_eq hb]

/-- Corollary `\ref{maincorfermi}`: `(1, ..., 1)`-separability is preserved when `d ≥ 3` and every
pair `s < t` belongs to some `3`-element set `S` on which `V₀, Y₀` are generalized partially
Fermi isospectral. -/
theorem isCompleteSeparable_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {V₀ Y₀ : (Fin d → ℤ) → ℝ}
    (hV : IsLatticePeriodic q V₀) (hY : IsLatticePeriodic q Y₀)
    (hsep : IsBlockSeparable (b := fun _ : Fin d ↦ 1) (by simp : ∑ _ : Fin d, 1 = d)
      (fun n ↦ (V₀ n : ℂ)))
    (hpair : ∀ s t : Fin d, s < t →
      ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
        IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2) :
    IsBlockSeparable (b := fun _ : Fin d ↦ 1) (by simp : ∑ _ : Fin d, 1 = d)
      (fun n ↦ (Y₀ n : ℂ)) := by
  have hb : ∑ _ : Fin d, (1 : ℕ) = d := by simp
  refine isBlockSeparable_of_isGenPartialFermiIsospectral hq hq_cop hb (by omega : 2 ≤ d)
    hV hY hsep fun i m him ks kt ↦ ?_
  rw [blockIndex_ones_eq hb, blockIndex_ones_eq hb]; exact hpair i m him

/-! ### 5. Non-Vacuity Witness on Non-Trivial Separable Potentials -/

/-- Lattice translation along coordinate `0` preserves the Floquet characteristic polynomial
via diagonal conjugation by `diag(ρ^0_{n_0})` in Fourier space. -/
private lemma isFloquetIsospectral_shift_zero (hq : ∀ j, 0 < q j)
    {V : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hd : 0 < d) :
    IsFloquetIsospectral hq V (fun n ↦ V (n + Pi.single ⟨0, hd⟩ 1)) := by
  let j₀ : Fin d := ⟨0, hd⟩
  let Y : (Fin d → ℤ) → ℂ := fun n ↦ V (n + Pi.single j₀ 1)
  have hdft_shift : ∀ l : FundDom q,
      dftCoeff q Y (fundDomToInt l) = rho q j₀ (l j₀ : ℕ) * dftCoeff q V (fundDomToInt l) := by
    intro l
    let e := shiftFundDomEquiv hq (intToFundDom hq (Pi.single j₀ 1))
    simp only [dftCoeff_def, mul_left_comm (((totalPeriod q : ℂ))⁻¹), Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have he_val : ∀ j : Fin d, (e n j : ℕ) = ((n j : ℕ) + if j = j₀ then 1 else 0) % q j := by
      intro j; simp only [e, shiftFundDomEquiv_apply_val, intToFundDom_apply, Pi.single_apply]
      split_ifs with hjj
      · subst hjj
        by_cases hq1 : q j₀ = 1
        · have hn0 : (n j₀ : ℕ) = 0 := by have := (n j₀).isLt; omega
          simp [hq1, hn0]
        · have h1 : (1 : ℤ) % (q j₀ : ℤ) = (1 : ℕ) := by
            exact_mod_cast Nat.mod_eq_of_lt (by have := hq j₀; omega)
          rw [h1, Int.toNat_natCast]
      · simp
    have hY_val : Y (fundDomToInt n) = V (fundDomToInt (e n)) := by
      dsimp [Y]; rw [← hV.apply_fundDomToInt_intToFundDom hq (fundDomToInt n + Pi.single j₀ 1)]
      congr 2; ext j
      simp only [intToFundDom_apply, Pi.add_apply, fundDomToInt_apply, Pi.single_apply, he_val]
      split_ifs with hjj
      · subst hjj
        rw [show ((n j₀ : ℕ) : ℤ) + 1 = (((n j₀ : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
          ← Int.natCast_emod, Int.toNat_natCast]
      · simp only [add_zero]
        rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [hY_val]
    have hprod : (∏ j : Fin d, rho q j (-(fundDomToInt l j * ((n j : ℕ) : ℤ)))) =
        rho q j₀ (l j₀ : ℕ) *
          ∏ j : Fin d, rho q j (-(fundDomToInt l j * ((e n j : ℕ) : ℤ))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), ← mul_assoc]
      congr 1
      · simp only [he_val j₀, ↓reduceIte, fundDomToInt_apply]
        have hn := (n j₀).isLt
        by_cases hn1 : (n j₀ : ℕ) + 1 = q j₀
        · rw [hn1, Nat.mod_self, Nat.cast_zero, mul_zero, neg_zero, rho_zero, mul_one,
            ← rho_add_mul_period q j₀ (-(((l j₀ : ℕ) : ℤ) * ((n j₀ : ℕ) : ℤ))) ((l j₀ : ℕ) : ℤ)]
          congr 1
          have : ((n j₀ : ℕ) : ℤ) + 1 = (q j₀ : ℤ) := by exact_mod_cast hn1
          linear_combination -((l j₀ : ℕ) : ℤ) * this
        · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_one, ← rho_add]
          congr 1; ring
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjj : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [he_val j, hjj, Nat.mod_eq_of_lt (n j).isLt]
    rw [hprod]; ring
  rw [isFloquetIsospectral_def]; intro k lam
  let zK : Fin d → ℂ := fun j ↦
    Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / (q j : ℂ))
  have hzK_ne : ∀ j, zK j ≠ 0 := fun j ↦ Complex.exp_ne_zero _
  have hchar : ∀ W : (Fin d → ℤ) → ℂ,
      floquetCharPoly hq W (fun j ↦ (k j : ℂ)) lam =
        (diagLaplacianMatrix q zK + fourierPotentialMatrix q W -
          lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
    intro W
    have hpow : (fun j ↦ zK j ^ q j) =
        fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ)) := by
      ext j; dsimp [zK]; rw [← Complex.exp_nat_mul]; congr 1
      have hq0 : (q j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq j).ne'
      field_simp [hq0]
    rw [← rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hq W hzK_ne lam,
      rescaledBlochCharPoly_def, rescaledFloquetMatrix_def, hpow,
      floquetCharPoly_def, blochCharPoly_def]
  rw [hchar V, hchar Y]
  let D : Matrix (FundDom q) (FundDom q) ℂ :=
    Matrix.diagonal fun n : FundDom q ↦ rho q j₀ (n j₀ : ℕ)
  let Dinv : Matrix (FundDom q) (FundDom q) ℂ :=
    Matrix.diagonal fun n : FundDom q ↦ (rho q j₀ (n j₀ : ℕ))⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext a b; simp only [D, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with hab
    · subst hab; exact mul_inv_cancel₀ (rho_ne_zero q j₀ _)
    · simp
  have hconj : D * (diagLaplacianMatrix q zK + fourierPotentialMatrix q V -
      lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)) * Dinv =
      diagLaplacianMatrix q zK + fourierPotentialMatrix q Y -
        lam • (1 : Matrix (FundDom q) (FundDom q) ℂ) := by
    ext n n'
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, D, Dinv,
      Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply, fourierPotentialMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hnn
    · subst hnn; simp only [sub_self, dftCoeff_zero, mul_one]
      have hY0 : latticeAvg q Y = latticeAvg q V := by
        simpa [dftCoeff_zero] using hdft_shift (zeroFundDom hq)
      rw [hY0]
      have hinv := mul_inv_cancel₀ (rho_ne_zero q j₀ (n j₀ : ℕ))
      calc
        _ = (rho q j₀ (n j₀ : ℕ) * (rho q j₀ (n j₀ : ℕ))⁻¹) *
              ((∑ j : Fin d, (rho q j (n j : ℕ) * zK j + (rho q j (n j : ℕ) * zK j)⁻¹)) +
                latticeAvg q V - lam) := by ring
        _ = _ := by rw [hinv, one_mul]
    · simp only [zero_add, mul_zero, sub_zero]
      let l := intToFundDom hq (fundDomToInt n - fundDomToInt n')
      have hl_per : ∀ (W : (Fin d → ℤ) → ℂ),
          dftCoeff q W (fundDomToInt n - fundDomToInt n') = dftCoeff q W (fundDomToInt l) :=
        fun W ↦ by
          rw [← isLatticePeriodic_mod (dftCoeff_periodic q W) (fundDomToInt n - fundDomToInt n'),
            fundDomToInt_intToFundDom]
      rw [hl_per Y, hl_per V, hdft_shift l]
      have hrho_l : rho q j₀ (l j₀ : ℕ) =
          rho q j₀ (n j₀ : ℕ) * (rho q j₀ (n' j₀ : ℕ))⁻¹ := by
        rw [← rho_sub, ← rho_mod q j₀ (((n j₀ : ℕ) : ℤ) - ((n' j₀ : ℕ) : ℤ))]; congr 1
        simp only [l, intToFundDom_apply, Pi.sub_apply, fundDomToInt_apply]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hq j₀).ne'))
      rw [hrho_l]; ring
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDDinv,
    Matrix.det_one, one_mul]

/-- Non-vacuity witness: in dimension `d = 3` with pairwise coprime periods `q = (2, 3, 5)`,
there exist distinct, non-constant, `Γ`-periodic, `(1, 1, 1)`-separable real potentials `V₀ ≠ Y₀`
that are generalized partially Fermi isospectral on every coordinate triple (in fact Floquet
isospectral), jointly satisfying all hypotheses of Theorems `\ref{theofer1}` and
`\ref{maincorfermi}`. -/
theorem exists_nonTrivial_partialFermiIsospectral_separable :
    ∃ (q : Fin 3 → ℕ) (V₀ Y₀ : (Fin 3 → ℤ) → ℝ) (hq : ∀ j, 0 < q j),
      Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) ∧
      IsLatticePeriodic q V₀ ∧
      IsLatticePeriodic q Y₀ ∧
      V₀ ≠ Y₀ ∧
      (¬ ∃ c : ℝ, ∀ n, V₀ n = c) ∧
      (¬ ∃ c : ℝ, ∀ n, Y₀ n = c) ∧
      IsBlockSeparable (b := fun _ : Fin 3 ↦ 1) (by decide : ∑ _ : Fin 3, 1 = 3)
        (fun n ↦ (V₀ n : ℂ)) ∧
      IsBlockSeparable (b := fun _ : Fin 3 ↦ 1) (by decide : ∑ _ : Fin 3, 1 = 3)
        (fun n ↦ (Y₀ n : ℂ)) ∧
      ∀ s t : Fin 3, s < t →
        ∃ (lam1 lam2 : ℂ) (S : Finset (Fin 3)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
          IsGenPartialFermiIsospectral hq
            (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2 := by
  let q : Fin 3 → ℕ := ![2, 3, 5]
  have hq : ∀ j : Fin 3, 0 < q j := fun j ↦ by fin_cases j <;> decide
  have hq_cop : Pairwise (fun i j : Fin 3 ↦ Nat.Coprime (q i) (q j)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  let V₀ : (Fin 3 → ℤ) → ℝ := fun n ↦
    (if n 0 % 2 = 0 then 1 else 0) +
    (if n 1 % 3 = 0 then 2 else 0) +
    (if n 2 % 5 = 0 then 3 else 0)
  let Y₀ : (Fin 3 → ℤ) → ℝ := fun n ↦ V₀ (n + Pi.single 0 1)
  have hV : IsLatticePeriodic q V₀ := by
    rw [isLatticePeriodic_def]; intro n j
    fin_cases j <;> simp [V₀, q]
  have hY : IsLatticePeriodic q Y₀ := by
    rw [isLatticePeriodic_def]; intro n j; dsimp [Y₀]; rw [add_right_comm]
    exact (isLatticePeriodic_def q V₀).mp hV (n + Pi.single 0 1) j
  have hVY_ne : V₀ ≠ Y₀ := fun h ↦ by
    have h0 := congrFun h 0; simp [V₀, Y₀] at h0
  have hV_nonconst : ¬ ∃ c : ℝ, ∀ n, V₀ n = c := fun ⟨c, hc⟩ ↦ by
    have h0 := hc 0; have h1 := hc ![1, 1, 1]; simp [V₀] at h0 h1; linarith
  have hY_nonconst : ¬ ∃ c : ℝ, ∀ n, Y₀ n = c := fun ⟨c, hc⟩ ↦ by
    have h0 := hc 0; have h1 := hc ![1, 1, 1]; simp [Y₀, V₀] at h0 h1; linarith
  have hV_sep : IsBlockSeparable (b := fun _ : Fin 3 ↦ 1) (by decide : ∑ _ : Fin 3, 1 = 3)
      (fun n ↦ (V₀ n : ℂ)) := by
    rw [isBlockSeparable_ones_iff_sum_univ]
    refine ⟨fun j x ↦ match j with
      | ⟨0, _⟩ => if x % 2 = 0 then 1 else 0
      | ⟨1, _⟩ => if x % 3 = 0 then 2 else 0
      | ⟨2, _⟩ => if x % 5 = 0 then 3 else 0, fun n ↦ ?_⟩
    rw [Fin.sum_univ_three]; simp only [V₀, Complex.ofReal_add]; split_ifs <;> norm_num
  have hfloq : IsFloquetIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) := by
    simpa [Y₀] using isFloquetIsospectral_shift_zero hq hV.ofReal (by decide : 0 < 3)
  have hpair : ∀ s t : Fin 3, s < t →
      ∃ (lam1 lam2 : ℂ) (S : Finset (Fin 3)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
        IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2 :=
    fun s t _ ↦ ⟨0, 0, Finset.univ, Finset.mem_univ s, Finset.mem_univ t, by decide,
      (isPartialFermiIsospectral_def _ _ _ _ 0).mp
        ((hfloq.isFermiIsospectral 0).isPartialFermiIsospectral Finset.univ_nonempty)⟩
  have hY_sep :=
    isCompleteSeparable_of_isGenPartialFermiIsospectral hq hq_cop (by decide : 3 ≤ 3) hV hY hV_sep
      hpair
  exact ⟨q, V₀, Y₀, hq, hq_cop, hV, hY, hVY_ne, hV_nonconst, hY_nonconst, hV_sep, hY_sep, hpair⟩

end Papers.arxiv_2511_03940
