module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.WNUMinion

/-!
# Undecidability of Weak Near-Unanimity Polymorphism Meta-Problems

This module completes Section 6.6 of Larrauri (`arXiv:2504.04639`, `main.tex:2974-3128`), proving
internality of `wnuGridInterp` and `wnuTriInterp` at arity `4` with respect to `wnuDesc`
(Claims 2–6) and **Theorem `th:minor_identities_main` (2)(i)–(iv)**: undecidability of deciding,
for finite templates `(A, B)` with `|A| ≤ 3` (specifically `A = K_3^4`), whether `Pol(A, B)`
contains WNU polymorphisms of (i) all arities `k ≥ 3`, (ii) some arity `k ≥ 3`, (iii) all but
finitely many arities `k ≥ 3`, or (iv) infinitely many arities `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2504_04639

section WNUUndecidability

/-! ### Internality at Arity 4 w.r.t. `wnuDesc` (Claims 2–6, `main.tex:2974-3120`) -/

private theorem wnuPart_mem_minor {k : ℕ} {n m : ℕ+} (ω : WNUPart k n)
    (π : Fin n → Fin m) (x : Fin k) (j : Fin m) :
    x ∈ (ω.minor π).part j ↔ π (ω.indexOf x) = j :=
  (WNUPart.mem_part_iff _ x j).trans (by rw [WNUPart.indexOf_minor])

private theorem wnuPart_mem_ofFun {k : ℕ} {n : ℕ+} (f : Fin k → Fin n)
    (x : Fin k) (j : Fin n) :
    x ∈ (WNUPart.ofFun f).part j ↔ f x = j :=
  (WNUPart.mem_part_iff _ x j).trans (by rw [WNUPart.indexOf_ofFun])

private theorem wnu_quot_exact {n : ℕ+} {a b : allWnuMinion.Elem n}
    (h : (Quotient.mk (descSetoid wnuDesc n) a : (quotMinion wnuDesc).Elem n) =
      Quotient.mk _ b) : descEquiv wnuDesc a b :=
  Quotient.exact h

private theorem wnu_partialHom_card_one (F : PartialMinionHom allWnuMinion
    (quotMinion wnuDesc) 4) (x : allWnuMinion.Elem 2)
    (hx : allWnuCard x ⟨0, by decide⟩ = 1) :
    ∃ r : allWnuMinion.Elem 2, F.toFun (by decide) x = Quotient.mk _ r ∧
      allWnuCard r ⟨0, by decide⟩ = 1 := by
  rcases x with ⟨q, e⟩
  have hk3 : 3 ≤ q.val := q.prop
  have hk2 : 2 ≤ q.val := by omega
  let L := q.val - 1
  have hL2 : 2 ≤ L := by omega
  -- Claim 5 witnesses `Y : Fin (L + 2) → overline{W}_q(2)` and `Z : Fin L → overline{W}_q(4)`
  let Y (i : ℕ) : allWnuMinion.Elem 2 := mkAllWnu q fun t : Fin q.val =>
    if t.val < q.val - i then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let Z (j : ℕ) : allWnuMinion.Elem 4 := mkAllWnu q fun t : Fin q.val =>
    if t.val < q.val - j - 2 then ⟨0, by decide⟩
    else if t.val = q.val - j - 2 then ⟨1, by decide⟩
    else if t.val = q.val - j - 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := fun _ => ⟨0, by decide⟩
  let π11 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := fun _ => ⟨1, by decide⟩
  let swap2 : Fin (2 : ℕ+) → Fin (2 : ℕ+) :=
    fun t => if t = ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let σA : Fin (4 : ℕ+) → Fin (2 : ℕ+)
    | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  let σB : Fin (4 : ℕ+) → Fin (2 : ℕ+)
    | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  let τ0 : Fin (4 : ℕ+) → Fin (2 : ℕ+)
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  let τ1 : Fin (4 : ℕ+) → Fin (2 : ℕ+)
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  let τ2 : Fin (4 : ℕ+) → Fin (2 : ℕ+)
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  have hY0 : allWnuMinion.minor (Y 0) π00 = Y 0 := by
    rw [mkAllWnu_minor]
    exact congrArg (mkAllWnu q) (funext fun t => by
      dsimp only [Function.comp_apply, π00]; simp [t.isLt])
  have hYend : allWnuMinion.minor (Y (L + 1)) π11 = Y (L + 1) := by
    rw [mkAllWnu_minor]
    exact congrArg (mkAllWnu q) (funext fun t => by
      dsimp only [Function.comp_apply, π11]; simp [show q.val - (L + 1) = 0 by omega])
  have hZA : ∀ j < L, allWnuMinion.minor (Z j) σA = ⟨q, e⟩ := by
    intro j hj
    obtain ⟨ω, rfl⟩ := Quotient.exists_rep e
    have hcard0 : (ω.part ⟨0, by decide⟩).card = 1 := hx
    have hcard1 : (ω.part ⟨1, by decide⟩).card = q.val - 1 := by
      have hs := ω.sum_card; rw [wnuSumFin2] at hs; omega
    rw [mkAllWnu_minor]
    let fA : Fin q.val → Fin (2 : ℕ+) := σA ∘ fun t : Fin q.val =>
      if t.val < q.val - j - 2 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
      else if t.val = q.val - j - 2 then ⟨1, by decide⟩
      else if t.val = q.val - j - 1 then ⟨2, by decide⟩
      else ⟨3, by decide⟩
    have hf : (WNUPart.ofFun fA).part ⟨0, by decide⟩ = {⟨q.val - j - 2, by omega⟩} := by
      ext t
      rw [wnuPart_mem_ofFun, Finset.mem_singleton]
      dsimp only [fA, Function.comp_apply]
      constructor
      · intro ht; split_ifs at ht with h1 h2 h3
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
        · exact Fin.ext h2
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
      · rintro rfl; simp [σA]
    have hfc0 : ((WNUPart.ofFun fA).part ⟨0, by decide⟩).card = 1 := by
      rw [hf, Finset.card_singleton]
    have hfc1 : ((WNUPart.ofFun fA).part ⟨1, by decide⟩).card = q.val - 1 := by
      have hs := (WNUPart.ofFun fA).sum_card; rw [wnuSumFin2, hfc0] at hs; omega
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound (s := wnuSetoid q.val hk2 2)
      (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, hfc0, hcard0, hfc1, hcard1⟩)))
  have hZB : ∀ j < L, allWnuMinion.minor (Z j) σB = ⟨q, e⟩ := by
    intro j hj
    obtain ⟨ω, rfl⟩ := Quotient.exists_rep e
    have hcard0 : (ω.part ⟨0, by decide⟩).card = 1 := hx
    have hcard1 : (ω.part ⟨1, by decide⟩).card = q.val - 1 := by
      have hs := ω.sum_card; rw [wnuSumFin2] at hs; omega
    rw [mkAllWnu_minor]
    let fB : Fin q.val → Fin (2 : ℕ+) := σB ∘ fun t : Fin q.val =>
      if t.val < q.val - j - 2 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
      else if t.val = q.val - j - 2 then ⟨1, by decide⟩
      else if t.val = q.val - j - 1 then ⟨2, by decide⟩
      else ⟨3, by decide⟩
    have hf : (WNUPart.ofFun fB).part ⟨0, by decide⟩ = {⟨q.val - j - 1, by omega⟩} := by
      ext t
      rw [wnuPart_mem_ofFun, Finset.mem_singleton]
      dsimp only [fB, Function.comp_apply]
      constructor
      · intro ht; split_ifs at ht with h1 h2 h3
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
        · exact Fin.ext h3
        · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (2 : ℕ+)) = ⟨0, by decide⟩) ht |>.elim
      · rintro rfl
        simp [σB, show ¬ q.val - j - 1 < q.val - j - 2 by omega,
          show q.val - j - 1 ≠ q.val - j - 2 by omega]
    have hfc0 : ((WNUPart.ofFun fB).part ⟨0, by decide⟩).card = 1 := by
      rw [hf, Finset.card_singleton]
    have hfc1 : ((WNUPart.ofFun fB).part ⟨1, by decide⟩).card = q.val - 1 := by
      have hs := (WNUPart.ofFun fB).sum_card; rw [wnuSumFin2, hfc0] at hs; omega
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound (s := wnuSetoid q.val hk2 2)
      (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, hfc0, hcard0, hfc1, hcard1⟩)))
  have hZ0 : ∀ j < L, allWnuMinion.minor (Z j) τ0 = Y j := by
    intro j hj
    rw [mkAllWnu_minor]
    refine congrArg (mkAllWnu q) (funext fun t => ?_)
    dsimp only [Function.comp_apply, τ0]
    split_ifs <;> first | rfl | omega
  have hZ1 : ∀ j < L, allWnuMinion.minor (Z j) τ1 = Y (j + 1) := by
    intro j hj
    rw [mkAllWnu_minor]
    refine congrArg (mkAllWnu q) (funext fun t => ?_)
    dsimp only [Function.comp_apply, τ1]
    split_ifs <;> first | rfl | omega
  have hZ2 : ∀ j < L, allWnuMinion.minor (Z j) τ2 = Y (j + 2) := by
    intro j hj
    rw [mkAllWnu_minor]
    exact congrArg (mkAllWnu q) (funext fun t => by
      dsimp only [Function.comp_apply, τ2]
      have hsub : q.val - (j + 2) = q.val - j - 2 := by omega
      rw [hsub]; split_ifs <;> rfl)
  -- Now inspect the image `r` of `⟨q, e⟩`, `rY i` of `Y i`, `rZ j` of `Z j` under `F`
  obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (2 : ℕ+) ≤ 4) ⟨q, e⟩)
  refine ⟨r, hr.symm, ?_⟩
  let rY (i : ℕ) : allWnuMinion.Elem 2 := Quotient.out (F.toFun (by decide : (2 : ℕ+) ≤ 4) (Y i))
  let rZ (j : ℕ) : allWnuMinion.Elem 4 := Quotient.out (F.toFun (by decide : (4 : ℕ+) ≤ 4) (Z j))
  have hrY : ∀ i, F.toFun (by decide : (2 : ℕ+) ≤ 4) (Y i) = Quotient.mk _ (rY i) :=
    fun i => (Quotient.out_eq _).symm
  have hrZ : ∀ j, F.toFun (by decide : (4 : ℕ+) ≤ 4) (Z j) = Quotient.mk _ (rZ j) :=
    fun j => (Quotient.out_eq _).symm
  -- Boundary identities: `rY 0 ∈ C_0` (`card 1 = 0`) and `rY (L + 1) ∈ D_0` (`card 0 = 0`)
  have hrY0 : allWnuCard (rY 0) ⟨1, by decide⟩ = 0 := by
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor (rY 0) π00) (rY 0) := by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (2 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Y 0) π00
      rw [hY0, hrY 0] at h; exact h.symm
    have h0 := descEquiv_wnu_card_zero hdeq ⟨1, by decide⟩
    have hl : allWnuCard (allWnuMinion.minor (rY 0) π00) ⟨1, by decide⟩ = 0 := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin2]; simp [π00]
    rw [hl] at h0; exact h0.mp rfl
  have hrYend : allWnuCard (rY (L + 1)) ⟨0, by decide⟩ = 0 := by
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor (rY (L + 1)) π11) (rY (L + 1)) := by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (2 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Y (L + 1)) π11
      rw [hYend, hrY (L + 1)] at h; exact h.symm
    have h0 := descEquiv_wnu_card_zero hdeq ⟨0, by decide⟩
    have hl : allWnuCard (allWnuMinion.minor (rY (L + 1)) π11) ⟨0, by decide⟩ = 0 := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin2]; simp [π11]
    rw [hl] at h0; exact h0.mp rfl
  have hdeqA : ∀ j < L, descEquiv wnuDesc (allWnuMinion.minor (rZ j) σA) r := fun j hj => by
    apply wnu_quot_exact
    have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Z j) σA
    rw [hZA j hj, ← hr, hrZ j] at h; exact h.symm
  have hdeqB : ∀ j < L, descEquiv wnuDesc (allWnuMinion.minor (rZ j) σB) r := fun j hj => by
    apply wnu_quot_exact
    have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Z j) σB
    rw [hZB j hj, ← hr, hrZ j] at h; exact h.symm
  have hdeq0 : ∀ j < L, descEquiv wnuDesc (allWnuMinion.minor (rZ j) τ0) (rY j) := fun j hj => by
    apply wnu_quot_exact
    have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Z j) τ0
    rw [hZ0 j hj, hrY j, hrZ j] at h; exact h.symm
  have hdeq1 : ∀ j < L, descEquiv wnuDesc (allWnuMinion.minor (rZ j) τ1) (rY (j + 1)) :=
    fun j hj => by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Z j) τ1
      rw [hZ1 j hj, hrY (j + 1), hrZ j] at h; exact h.symm
  have hdeq2 : ∀ j < L, descEquiv wnuDesc (allWnuMinion.minor (rZ j) τ2) (rY (j + 2)) :=
    fun j hj => by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) (Z j) τ2
      rw [hZ2 j hj, hrY (j + 2), hrZ j] at h; exact h.symm
  -- Helper unpacking `allWnuIsDStar` and `C_*` on `rZ j`
  have hsumR : allWnuCard r ⟨0, by decide⟩ + allWnuCard r ⟨1, by decide⟩ = r.1.val := by
    have h := allWnuCard_sum r; rw [wnuSumFin2] at h; exact h
  have hrGe3 : 3 ≤ r.1.val := r.1.prop
  -- Case split on the 6-part partition `{D_0, D_1, C_0, C_1, D_*, C_*}` of `r`
  by_contra hne1
  by_cases hD0 : allWnuCard r ⟨0, by decide⟩ = 0
  · -- Case 1: `r ∈ D_0` → `rZ j` has blocks 1 and 2 empty, so `rY 0 ~_D rY (L + 1)`
    have hstep : ∀ j ≤ L + 1, allWnuCard (rY j) ⟨1, by decide⟩ = 0 := by
      intro j; induction j with
      | zero => intro _; exact hrY0
      | succ j ih =>
        intro hj
        by_cases hjL : j < L
        · have hz1 : allWnuCard (rZ j) ⟨1, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeqA j hjL) ⟨0, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [σA, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at this
            exact this.mpr hD0
          have hz2 : allWnuCard (rZ j) ⟨2, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeqB j hjL) ⟨0, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [σB, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at this
            exact this.mpr hD0
          have h3 : allWnuCard (rZ j) ⟨3, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeq0 j hjL) ⟨1, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [τ0, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero, zero_add] at this
            exact this.mpr (ih (by omega))
          have h1 := descEquiv_wnu_card_zero (hdeq1 j hjL) ⟨1, by decide⟩
          rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at h1
          simp only [τ1, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero, zero_add] at h1
          exact h1.mp (by omega)
        · have hjEq : j = L := by omega
          subst hjEq
          have hj0 : L - 1 < L := by omega
          have hz1 : allWnuCard (rZ (L - 1)) ⟨1, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeqA (L - 1) hj0) ⟨0, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [σA, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at this
            exact this.mpr hD0
          have hz2 : allWnuCard (rZ (L - 1)) ⟨2, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeqB (L - 1) hj0) ⟨0, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [σB, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at this
            exact this.mpr hD0
          have h3 : allWnuCard (rZ (L - 1)) ⟨2, by decide⟩ +
              allWnuCard (rZ (L - 1)) ⟨3, by decide⟩ = 0 := by
            have := descEquiv_wnu_card_zero (hdeq1 (L - 1) hj0) ⟨1, by decide⟩
            rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
            simp only [τ1, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero, zero_add] at this
            have hidx : L - 1 + 1 = L := by omega
            rw [hidx] at this
            exact this.mpr (ih (by omega))
          have h2 := descEquiv_wnu_card_zero (hdeq2 (L - 1) hj0) ⟨1, by decide⟩
          rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at h2
          simp only [τ2, Fin.mk.injEq, zero_ne_one, ↓reduceIte, zero_add] at h2
          have hidx2 : L - 1 + 2 = L + 1 := by omega
          rw [hidx2] at h2
          exact h2.mp (by omega)
    have h1 := hstep (L + 1) le_rfl
    have hs := allWnuCard_sum (rY (L + 1))
    rw [wnuSumFin2, hrYend, h1] at hs
    have := (rY (L + 1)).1.prop; omega
  · by_cases hC0 : allWnuCard r ⟨1, by decide⟩ = 0
    · -- Case 2: `r ∈ C_0` → all 4 blocks of `rZ 0` are empty, contradicting `k ≥ 3`
      have h0 : allWnuCard (rZ 0) ⟨0, by decide⟩ + allWnuCard (rZ 0) ⟨2, by decide⟩ +
          allWnuCard (rZ 0) ⟨3, by decide⟩ = 0 := by
        have := descEquiv_wnu_card_zero (hdeqA 0 (by omega)) ⟨1, by decide⟩
        rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
        simp only [σA, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero] at this
        have := this.mpr hC0; omega
      have h1 : allWnuCard (rZ 0) ⟨0, by decide⟩ + allWnuCard (rZ 0) ⟨1, by decide⟩ +
          allWnuCard (rZ 0) ⟨3, by decide⟩ = 0 := by
        have := descEquiv_wnu_card_zero (hdeqB 0 (by omega)) ⟨1, by decide⟩
        rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
        simp only [σB, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero] at this
        have := this.mpr hC0; omega
      have hs := allWnuCard_sum (rZ 0)
      rw [wnuSumFin4] at hs
      have := (rZ 0).1.prop; omega
    · by_cases hC1 : allWnuCard r ⟨1, by decide⟩ = 1
      · -- Case 3: `r ∈ C_1` → `|z(0)|+|z(2)|+|z(3)| = |z(0)|+|z(1)|+|z(3)| = 1` → sum ≤ 2 < 3
        have h0 : allWnuCard (rZ 0) ⟨0, by decide⟩ + allWnuCard (rZ 0) ⟨2, by decide⟩ +
            allWnuCard (rZ 0) ⟨3, by decide⟩ = 1 := by
          have := descEquiv_wnu_card_one (hdeqA 0 (by omega)) ⟨1, by decide⟩
          rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
          simp only [σA, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero] at this
          have := this.mpr hC1; omega
        have h1 : allWnuCard (rZ 0) ⟨0, by decide⟩ + allWnuCard (rZ 0) ⟨1, by decide⟩ +
            allWnuCard (rZ 0) ⟨3, by decide⟩ = 1 := by
          have := descEquiv_wnu_card_one (hdeqB 0 (by omega)) ⟨1, by decide⟩
          rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at this
          simp only [σB, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero] at this
          have := this.mpr hC1; omega
        have hs := allWnuCard_sum (rZ 0)
        rw [wnuSumFin4] at hs
        have := (rZ 0).1.prop; omega
      · -- Now `2 ≤ |r(0)|` and `2 ≤ |r(1)|`, so `r ∈ D_*` or `r ∈ C_*`
        have hr0ge2 : 2 ≤ allWnuCard r ⟨0, by decide⟩ := by omega
        have hr1ge2 : 2 ≤ allWnuCard r ⟨1, by decide⟩ := by omega
        by_cases hDstar : allWnuIsDStar r
        · -- Case 4: `r ∈ D_*` → `0 ∈ rZ(0).part 1` and `0 ∈ rZ(0).part 2`, disjoint contradiction
          have hA : allWnuIsDStar (allWnuMinion.minor (rZ 0) σA) :=
            (descEquiv_wnu_dstar (hdeqA 0 (by omega))).mpr hDstar
          have hB : allWnuIsDStar (allWnuMinion.minor (rZ 0) σB) :=
            (descEquiv_wnu_dstar (hdeqB 0 (by omega))).mpr hDstar
          rcases hrz0 : rZ 0 with ⟨qz, ez⟩
          obtain ⟨ωz, rfl⟩ := Quotient.exists_rep ez
          rw [hrz0] at hA hB
          have hm1 : ⟨0, by have := qz.prop; omega⟩ ∈ ωz.part ⟨1, by decide⟩ := by
            have h : ⟨0, by have := qz.prop; omega⟩ ∈ (ωz.minor σA).part ⟨0, by decide⟩ := hA.2.2
            rw [wnuPart_mem_minor] at h
            have hidx : ωz.indexOf ⟨0, by have := qz.prop; omega⟩ = ⟨1, by decide⟩ := by
              generalize hj : ωz.indexOf ⟨0, by have := qz.prop; omega⟩ = j at h
              fin_cases j <;> simp [σA] at h ⊢
            exact (ωz.mem_part_iff _ _).mpr hidx
          have hm2 : ⟨0, by have := qz.prop; omega⟩ ∈ ωz.part ⟨2, by decide⟩ := by
            have h : ⟨0, by have := qz.prop; omega⟩ ∈ (ωz.minor σB).part ⟨0, by decide⟩ := hB.2.2
            rw [wnuPart_mem_minor] at h
            have hidx : ωz.indexOf ⟨0, by have := qz.prop; omega⟩ = ⟨2, by decide⟩ := by
              generalize hj : ωz.indexOf ⟨0, by have := qz.prop; omega⟩ = j at h
              fin_cases j <;> simp [σB] at h ⊢
            exact (ωz.mem_part_iff _ _).mpr hidx
          exact Finset.disjoint_left.mp (ωz.disjoint ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
            hm1 hm2
        · -- Case 5: `r ∈ C_*` (i.e. `r^{(1, 0)} ∈ D_*`)
          have hCstar : allWnuIsDStar (allWnuMinion.minor r swap2) := by
            rcases hrr : r with ⟨qr, er⟩
            obtain ⟨ωr, rfl⟩ := Quotient.exists_rep er
            rw [hrr] at hr0ge2 hr1ge2 hDstar
            change 2 ≤ ((ωr.minor swap2).part ⟨0, by decide⟩).card ∧
              2 ≤ ((ωr.minor swap2).part ⟨1, by decide⟩).card ∧
              ⟨0, by have := qr.prop; omega⟩ ∈ (ωr.minor swap2).part ⟨0, by decide⟩
            have hp0 : (ωr.minor swap2).part ⟨0, by decide⟩ = ωr.part ⟨1, by decide⟩ := by
              ext t; rw [wnuPart_mem_minor, ωr.mem_part_iff]
              generalize hj : ωr.indexOf t = j; fin_cases j <;> simp [swap2]
            have hp1 : (ωr.minor swap2).part ⟨1, by decide⟩ = ωr.part ⟨0, by decide⟩ := by
              ext t; rw [wnuPart_mem_minor, ωr.mem_part_iff]
              generalize hj : ωr.indexOf t = j; fin_cases j <;> simp [swap2]
            rw [hp0, hp1]
            refine ⟨hr1ge2, hr0ge2, ?_⟩
            obtain ⟨t, ht⟩ := ωr.cover ⟨0, by have := qr.prop; omega⟩
            fin_cases t
            · exact (hDstar ⟨hr0ge2, hr1ge2, ht⟩).elim
            · exact ht
          -- Helper: for any `j < L`, `rZ j` has `2 ≤ |part 1|`, `2 ≤ |part 2|`, `0 ∉ part 1 ∪ 2`
          have hzProps : ∀ j < L, ∀ (qz : WNUIdx) (ωz : WNUPart qz.val 4),
              rZ j = ⟨qz, Quotient.mk _ ωz⟩ →
              2 ≤ (ωz.part ⟨1, by decide⟩).card ∧ 2 ≤ (ωz.part ⟨2, by decide⟩).card ∧
              ⟨0, by have := qz.prop; omega⟩ ∉ ωz.part ⟨1, by decide⟩ ∧
              ⟨0, by have := qz.prop; omega⟩ ∉ ωz.part ⟨2, by decide⟩ := by
            intro j hj qz ωz hEq
            have hA : allWnuIsDStar (allWnuMinion.minor (allWnuMinion.minor (rZ j) σA) swap2) :=
              (descEquiv_wnu_cstar (hdeqA j hj)).mpr hCstar
            have hB : allWnuIsDStar (allWnuMinion.minor (allWnuMinion.minor (rZ j) σB) swap2) :=
              (descEquiv_wnu_cstar (hdeqB j hj)).mpr hCstar
            rw [hEq] at hA hB
            have hA1 : 2 ≤ (ωz.part ⟨1, by decide⟩).card := by
              have h := hA.2.1
              change 2 ≤ (((ωz.minor σA).minor swap2).part ⟨1, by decide⟩).card at h
              rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin2] at h
              simp only [swap2, Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte, add_zero] at h
              rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4] at h
              simp only [σA, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at h
              exact h
            have hB2 : 2 ≤ (ωz.part ⟨2, by decide⟩).card := by
              have h := hB.2.1
              change 2 ≤ (((ωz.minor σB).minor swap2).part ⟨1, by decide⟩).card at h
              rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin2] at h
              simp only [swap2, Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte, add_zero] at h
              rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4] at h
              simp only [σB, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add] at h
              exact h
            have hA0 : ⟨0, by have := qz.prop; omega⟩ ∉ ωz.part ⟨1, by decide⟩ := by
              intro hmem
              have h : ⟨0, by have := qz.prop; omega⟩ ∈
                  ((ωz.minor σA).minor swap2).part ⟨0, by decide⟩ := hA.2.2
              have hmem1 : ⟨0, by have := qz.prop; omega⟩ ∈
                  ((ωz.minor σA).minor swap2).part ⟨1, by decide⟩ := by
                rw [wnuPart_mem_minor, WNUPart.indexOf_minor, (ωz.mem_part_iff _ _).mp hmem]
                rfl
              exact Finset.disjoint_left.mp (((ωz.minor σA).minor swap2).disjoint
                ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) h hmem1
            have hB0 : ⟨0, by have := qz.prop; omega⟩ ∉ ωz.part ⟨2, by decide⟩ := by
              intro hmem
              have h : ⟨0, by have := qz.prop; omega⟩ ∈
                  ((ωz.minor σB).minor swap2).part ⟨0, by decide⟩ := hB.2.2
              have hmem1 : ⟨0, by have := qz.prop; omega⟩ ∈
                  ((ωz.minor σB).minor swap2).part ⟨1, by decide⟩ := by
                rw [wnuPart_mem_minor, WNUPart.indexOf_minor, (ωz.mem_part_iff _ _).mp hmem]
                rfl
              exact Finset.disjoint_left.mp (((ωz.minor σB).minor swap2).disjoint
                ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) h hmem1
            exact ⟨hA1, hB2, hA0, hB0⟩
          -- First show `rY 1 ∈ D_*` using `rZ 0`
          have hrY1 : allWnuIsDStar (rY 1) := by
            rcases hEq : rZ 0 with ⟨qz, ez⟩
            obtain ⟨ωz, rfl⟩ := Quotient.exists_rep ez
            obtain ⟨h1ge, h2ge, h0n1, h0n2⟩ := hzProps 0 (by omega) qz ωz hEq
            have hz3empty : ωz.part ⟨3, by decide⟩ = ∅ := by
              have h0 := (descEquiv_wnu_card_zero (hdeq0 0 (by omega)) ⟨1, by decide⟩).mpr hrY0
              rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at h0
              have h0' : allWnuCard (rZ 0) ⟨3, by decide⟩ = 0 := by simpa [τ0] using h0
              rw [hEq] at h0'
              exact Finset.card_eq_zero.mp h0'
            have h0in0 : ⟨0, by have := qz.prop; omega⟩ ∈ ωz.part ⟨0, by decide⟩ := by
              obtain ⟨t, ht⟩ := ωz.cover ⟨0, by have := qz.prop; omega⟩
              fin_cases t
              · exact ht
              · exact (h0n1 ht).elim
              · exact (h0n2 ht).elim
              · rw [hz3empty] at ht; simp at ht
            have hdst : allWnuIsDStar (allWnuMinion.minor (rZ 0) τ1) := by
              rw [hEq]
              change 2 ≤ ((ωz.minor τ1).part ⟨0, by decide⟩).card ∧
                2 ≤ ((ωz.minor τ1).part ⟨1, by decide⟩).card ∧
                ⟨0, by have := qz.prop; omega⟩ ∈ (ωz.minor τ1).part ⟨0, by decide⟩
              refine ⟨?_, ?_, ?_⟩
              · rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4]
                simp only [τ1, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero]
                omega
              · rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4]
                simp only [τ1, Fin.mk.injEq, zero_ne_one, ↓reduceIte, add_zero, zero_add]
                omega
              · rw [wnuPart_mem_minor, (ωz.mem_part_iff _ _).mp h0in0]
            exact (descEquiv_wnu_dstar (hdeq1 0 (by omega))).mp hdst
          -- Induction: every `j` with `1 ≤ j ≤ L + 1` satisfies `rY j ∈ D_*` (contradicts `rY
          -- (L+1)`)
          have hallDstar : ∀ j, 1 ≤ j → j ≤ L + 1 → allWnuIsDStar (rY j) := by
            intro j; induction j with
            | zero => intro h; omega
            | succ j ih =>
              intro hj1 hjL
              by_cases hj0 : j = 0
              · subst hj0; exact hrY1
              · have hprev : allWnuIsDStar (rY j) := ih (by omega) (by omega)
                by_contra hnot
                have hj2 : j - 1 < L := by omega
                -- From `rZ (j - 1)`: `rY (j + 1) ∈ D_1`
                rcases hEq : rZ (j - 1) with ⟨qz, ez⟩
                obtain ⟨ωz, rfl⟩ := Quotient.exists_rep ez
                obtain ⟨h1ge, h2ge, h0n1, h0n2⟩ := hzProps (j - 1) hj2 qz ωz hEq
                have hprevZ : allWnuIsDStar (allWnuMinion.minor (rZ (j - 1)) τ1) := by
                  have h := hdeq1 (j - 1) hj2
                  rw [show j - 1 + 1 = j by omega] at h
                  exact (descEquiv_wnu_dstar h).mpr hprev
                rw [hEq] at hprevZ
                have h0in0 : ⟨0, by have := qz.prop; omega⟩ ∈ ωz.part ⟨0, by decide⟩ := by
                  have h : ⟨0, by have := qz.prop; omega⟩ ∈
                      (ωz.minor τ1).part ⟨0, by decide⟩ := hprevZ.2.2
                  rw [wnuPart_mem_minor] at h
                  generalize hj : ωz.indexOf ⟨0, by have := qz.prop; omega⟩ = t at h
                  fin_cases t
                  · exact (ωz.mem_part_iff _ _).mpr hj
                  · exact (h0n1 ((ωz.mem_part_iff _ _).mpr hj)).elim
                  · simp [τ1] at h
                  · simp [τ1] at h
                have hcard0pos : 1 ≤ (ωz.part ⟨0, by decide⟩).card :=
                  Finset.card_pos.mpr ⟨_, h0in0⟩
                have hcard0eq1 : (ωz.part ⟨0, by decide⟩).card = 1 := by
                  by_contra hne
                  have hge2 : 2 ≤ (ωz.part ⟨0, by decide⟩).card := by omega
                  have hdst : allWnuIsDStar (allWnuMinion.minor (rZ (j - 1)) τ2) := by
                    rw [hEq]
                    change 2 ≤ ((ωz.minor τ2).part ⟨0, by decide⟩).card ∧
                      2 ≤ ((ωz.minor τ2).part ⟨1, by decide⟩).card ∧
                      ⟨0, by have := qz.prop; omega⟩ ∈ (ωz.minor τ2).part ⟨0, by decide⟩
                    refine ⟨?_, ?_, ?_⟩
                    · rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4]
                      simp only [τ2, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero]
                      omega
                    · rw [WNUPart.card_minor, Finset.sum_filter, wnuSumFin4]
                      simp only [τ2, Fin.mk.injEq, zero_ne_one, ↓reduceIte, zero_add]
                      omega
                    · rw [wnuPart_mem_minor, (ωz.mem_part_iff _ _).mp h0in0]
                  have h := hdeq2 (j - 1) hj2
                  rw [show j - 1 + 2 = j + 1 by omega] at h
                  exact hnot ((descEquiv_wnu_dstar h).mp hdst)
                have hrYsucc1 : allWnuCard (rY (j + 1)) ⟨0, by decide⟩ = 1 := by
                  have h := descEquiv_wnu_card_one (hdeq2 (j - 1) hj2) ⟨0, by decide⟩
                  rw [show j - 1 + 2 = j + 1 by omega, allWnuCard_minor,
                    Finset.sum_filter, wnuSumFin4] at h
                  have h' : allWnuCard (rZ (j - 1)) ⟨0, by decide⟩ = 1 ↔
                      allWnuCard (rY (j + 1)) ⟨0, by decide⟩ = 1 := by simpa [τ2] using h
                  rw [hEq] at h'
                  exact h'.mp hcard0eq1
                have hltL : j < L := by
                  by_contra hge
                  have heqL : j + 1 = L + 1 := by omega
                  rw [heqL, hrYend] at hrYsucc1; omega
                -- Contradiction from `rZ j`: `|rZ j(0)| + |rZ j(1)| = 1` vs `2 ≤ |rZ j(1)|`
                rcases hEq' : rZ j with ⟨qz', ez'⟩
                obtain ⟨ωz', rfl⟩ := Quotient.exists_rep ez'
                obtain ⟨h1ge', _, _, _⟩ := hzProps j hltL qz' ωz' hEq'
                have hsum1 := (descEquiv_wnu_card_one (hdeq1 j hltL) ⟨0, by decide⟩).mpr hrYsucc1
                rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4] at hsum1
                have hsum1' : allWnuCard (rZ j) ⟨0, by decide⟩ +
                    allWnuCard (rZ j) ⟨1, by decide⟩ = 1 := by simpa [τ1] using hsum1
                rw [hEq'] at hsum1'
                change (ωz'.part ⟨0, by decide⟩).card + (ωz'.part ⟨1, by decide⟩).card = 1 at hsum1'
                omega
          have hbot := hallDstar (L + 1) (by omega) le_rfl
          rcases hEq : rY (L + 1) with ⟨qL, eL⟩
          obtain ⟨ωL, rfl⟩ := Quotient.exists_rep eL
          rw [hEq] at hrYend hbot
          have h0 : (ωL.part ⟨0, by decide⟩).card = 0 := hrYend
          have h2 : 2 ≤ (ωL.part ⟨0, by decide⟩).card := hbot.1
          omega

/-- Claims 2, 3, 6 (§6.6.1): `wnuGridInterp` is internal at arity `4` w.r.t. `wnuDesc`. -/
theorem wnuGridInterp_isInternal : wnuGridInterp.IsInternal wnuDesc 4 := by
  refine ⟨⟨by decide, fun _ _ => trivial, fun F x _ _ => by
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) x)
      exact ⟨r, trivial, hr⟩⟩, fun R => ?_⟩
  cases R with
  | O =>
    change (3 : ℕ+) ≤ 4 ∧
      (∀ {x y : allWnuMinion.Elem 3}, descEquiv wnuDesc x y →
        (allWnuCard x ⟨0, by decide⟩ = 0 ∧ allWnuCard x ⟨1, by decide⟩ = 0) →
        (allWnuCard y ⟨0, by decide⟩ = 0 ∧ allWnuCard y ⟨1, by decide⟩ = 0)) ∧
      (∀ (F : PartialMinionHom allWnuMinion (quotMinion wnuDesc) 4)
        (x : allWnuMinion.Elem 3), (3 : ℕ+) ≤ 4 →
        (allWnuCard x ⟨0, by decide⟩ = 0 ∧ allWnuCard x ⟨1, by decide⟩ = 0) →
        ∃ r : allWnuMinion.Elem 3,
          (allWnuCard r ⟨0, by decide⟩ = 0 ∧ allWnuCard r ⟨1, by decide⟩ = 0) ∧
          Quotient.mk _ r = F.toFun (by decide) x)
    refine ⟨by decide, fun h ⟨h0, h1⟩ =>
        ⟨(descEquiv_wnu_card_zero h ⟨0, by decide⟩).mp h0,
         (descEquiv_wnu_card_zero h ⟨1, by decide⟩).mp h1⟩, fun F x _ ⟨hx0, hx1⟩ => ?_⟩
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 4) x)
    let π333 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := fun _ => ⟨2, by decide⟩
    have hxEq : allWnuMinion.minor x π333 = x := by
      rcases x with ⟨q, e⟩
      refine Quotient.inductionOn e (fun ω => ?_) hx0 hx1
      intro h0 h1
      refine Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) ?_))
      ext i z
      rw [wnuPart_mem_minor]
      have h0e : ω.part ⟨0, by decide⟩ = ∅ := Finset.card_eq_zero.mp h0
      have h1e : ω.part ⟨1, by decide⟩ = ∅ := Finset.card_eq_zero.mp h1
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := hi
      interval_cases i
      · simp only [π333, Fin.mk.injEq, OfNat.ofNat_ne_zero, false_iff]
        rw [show (⟨0, hi⟩ : Fin (3 : ℕ+)) = ⟨0, by decide⟩ from rfl, h0e]
        exact Finset.notMem_empty z
      · simp only [π333, Fin.mk.injEq, Nat.reduceEqDiff, false_iff]
        rw [show (⟨1, hi⟩ : Fin (3 : ℕ+)) = ⟨1, by decide⟩ from rfl, h1e]
        exact Finset.notMem_empty z
      · have hmem : z ∈ ω.part ⟨2, by decide⟩ := by
          obtain ⟨⟨j, hjlt⟩, hj⟩ := ω.cover z
          have hj3 : j < 3 := hjlt
          interval_cases j
          · rw [h0e] at hj; exact absurd hj (Finset.notMem_empty z)
          · rw [h1e] at hj; exact absurd hj (Finset.notMem_empty z)
          · exact hj
        exact iff_of_true rfl hmem
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor r π333) r := by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (3 : ℕ+) ≤ 4) (by decide : (3 : ℕ+) ≤ 4) x π333
      rw [hxEq, ← hr] at h; exact h.symm
    have hr0 : allWnuCard r ⟨0, by decide⟩ = 0 := by
      have h := descEquiv_wnu_card_zero hdeq ⟨0, by decide⟩
      have hl : allWnuCard (allWnuMinion.minor r π333) ⟨0, by decide⟩ = 0 := by
        rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin3]; simp [π333]
      rw [hl] at h; exact h.mp rfl
    have hr1 : allWnuCard r ⟨1, by decide⟩ = 0 := by
      have h := descEquiv_wnu_card_zero hdeq ⟨1, by decide⟩
      have hl : allWnuCard (allWnuMinion.minor r π333) ⟨1, by decide⟩ = 0 := by
        rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin3]; simp [π333]
      rw [hl] at h; exact h.mp rfl
    exact ⟨r, ⟨hr0, hr1⟩, hr⟩
  | E1 =>
    dsimp only [wnuGridInterp_rel_E1]
    refine ⟨by decide, fun h hx => (descEquiv_wnu_card_one h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    let π : Fin (4 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
    have hx' : allWnuCard (allWnuMinion.minor x π) ⟨0, by decide⟩ = 1 := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4]
      simp only [π, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add]
      exact hx
    obtain ⟨r2, hr2, hr2_1⟩ := wnu_partialHom_card_one F (allWnuMinion.minor x π) hx'
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (4 : ℕ+) ≤ 4) x)
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor r π) r2 := by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) x π
      rw [hr2, ← hr] at h; exact h.symm
    have hrc : allWnuCard (allWnuMinion.minor r π) ⟨0, by decide⟩ =
        allWnuCard r ⟨2, by decide⟩ := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [π]
    have hr1 : allWnuCard r ⟨2, by decide⟩ = 1 := by
      have := descEquiv_wnu_card_one hdeq ⟨0, by decide⟩
      rw [hrc] at this; exact this.mpr hr2_1
    exact ⟨r, hr1, hr⟩
  | E2 =>
    dsimp only [wnuGridInterp_rel_E2]
    refine ⟨by decide, fun h hx => (descEquiv_wnu_card_one h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    let π : Fin (4 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
    have hx' : allWnuCard (allWnuMinion.minor x π) ⟨0, by decide⟩ = 1 := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4]
      simp only [π, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add]
      exact hx
    obtain ⟨r2, hr2, hr2_1⟩ := wnu_partialHom_card_one F (allWnuMinion.minor x π) hx'
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (4 : ℕ+) ≤ 4) x)
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor r π) r2 := by
      apply wnu_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) x π
      rw [hr2, ← hr] at h; exact h.symm
    have hrc : allWnuCard (allWnuMinion.minor r π) ⟨0, by decide⟩ =
        allWnuCard r ⟨2, by decide⟩ := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [π]
    have hr1 : allWnuCard r ⟨2, by decide⟩ = 1 := by
      have := descEquiv_wnu_card_one hdeq ⟨0, by decide⟩
      rw [hrc] at this; exact this.mpr hr2_1
    exact ⟨r, hr1, hr⟩

/-- Claim 2 (§6.6.2): `wnuTriInterp` is internal at arity `4` w.r.t. `wnuDesc`. -/
theorem wnuTriInterp_isInternal : wnuTriInterp.IsInternal wnuDesc 4 := by
  have hgrid := wnuGridInterp_isInternal
  refine ⟨hgrid.1, fun R => ?_⟩
  cases R with
  | O => exact hgrid.2 .O
  | E1 => exact hgrid.2 .E1
  | E2 => exact hgrid.2 .E2
  | W =>
    dsimp only [wnuTriInterp_rel_W]
    refine ⟨by decide, fun h hx => (descEquiv_wnu_card_zero h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 4) x)
    let π112 : Fin (3 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
    let π111 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := fun _ => ⟨0, by decide⟩
    have hxEq : allWnuMinion.minor x π112 = allWnuMinion.minor x π111 := by
      rcases x with ⟨q, e⟩
      refine Quotient.inductionOn e (fun ω => ?_) hx
      intro h2
      have he2 : ω.part ⟨2, by decide⟩ = ∅ := Finset.card_eq_zero.mp h2
      refine Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) ?_))
      ext i z
      rw [wnuPart_mem_minor, wnuPart_mem_minor]
      have hne2 : ω.indexOf z ≠ ⟨2, by decide⟩ := fun h => by
        have hm := (ω.mem_part_iff z ⟨2, by decide⟩).mpr h
        rw [he2] at hm; simp at hm
      generalize hj : ω.indexOf z = j at hne2 ⊢
      fin_cases j <;> simp [π112, π111] at hne2 ⊢
    have hdeq : descEquiv wnuDesc (allWnuMinion.minor r π112)
        (allWnuMinion.minor r π111) := by
      apply wnu_quot_exact
      have h1 := F.map_minor (by decide : (3 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) x π112
      have h2 := F.map_minor (by decide : (3 : ℕ+) ≤ 4) (by decide : (2 : ℕ+) ≤ 4) x π111
      rw [hxEq] at h1; rw [← hr] at h1 h2; exact h1.symm.trans h2
    have h0 := descEquiv_wnu_card_zero hdeq ⟨1, by decide⟩
    have hl : allWnuCard (allWnuMinion.minor r π112) ⟨1, by decide⟩ =
        allWnuCard r ⟨2, by decide⟩ := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin3]; simp [π112]
    have hr' : allWnuCard (allWnuMinion.minor r π111) ⟨1, by decide⟩ = 0 := by
      rw [allWnuCard_minor, Finset.sum_filter, wnuSumFin3]; simp [π111]
    rw [hl, hr'] at h0
    exact ⟨r, h0.mpr rfl, hr⟩

/-! ### Theorem `th:minor_identities_main` (2)(i)–(iv) (`main.tex:325-328, 3086-3127`) -/

private theorem strictMono_add_five :
    StrictMono (fun n : ℕ => (⟨n + 5, by omega⟩ : ℕ+)) := by
  intro a b hab; change a + 5 < b + 5; omega

/-- **Theorem `th:minor_identities_main` (2)(i)** (`main.tex:327, 3086-3093`):
Deciding whether `Pol(K_3^4, B)` (hence valid templates `(A, B)` with `|A| ≤ 3`) contains WNU
polymorphisms of every arity `k ≥ 3` is undecidable. -/
theorem undecidable_wnu_all :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 4) =>
      HasHom (completeStruct 3 4).toRelStruct B.toRelStruct ∧
      ∀ (k : ℕ) (hk : 3 ≤ k),
        ∃ f : (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).IsWNU f) := by
  have hM1 : Nonempty (allWnuMinion.Elem 1) :=
    ⟨mkAllWnu ⟨3, le_rfl⟩ (fun _ => ⟨0, by decide⟩)⟩
  have hUndec := undecidable_validTemplate_minionHom_of_interpretation hM1 wnuDesc_isFinite
    not_computablePred_homSet_grid wnuGridInterp_isInternal
    wnuGridInterp_finitelyEquivalent (by decide : (3 : ℕ+) ≤ 4) wnuDesc_ar_le_three
    (by decide : wnuGridInterp.dom.ar ≤ 3)
  intro hDec
  apply hUndec
  exact hDec.of_eq fun B =>
    and_congr_right fun _ => (hasMinionHom_allWnuMinion_iff _).symm

private theorem wnu_tri_reduction :
    ∃ f : FinRelStruct triangleSig → FinRelStruct (completeSig 3 4),
      Primrec f ∧
      ∀ (T : FinRelStruct triangleSig) (k : ℕ) (hk : 3 ≤ k),
        HasHom (triangleStruct ⟨k + 2, by omega⟩) T.toRelStruct ↔
          ∃ g : (polMinion (completeStruct 3 4).toRelStruct (f T).toRelStruct).Elem ⟨k, by omega⟩,
            (polMinion (completeStruct 3 4).toRelStruct (f T).toRelStruct).IsWNU g := by
  have hred := reduction_undecidability_disjointUnion (G := fun q : WNUIdx =>
      triangleStruct ⟨q.val + 2, by omega⟩)
    wnuDesc_isFinite wnuTriInterp_isInternal (by decide : (3 : ℕ+) ≤ 4)
    (fun q => by
      obtain ⟨h1, h2⟩ := wnuTriInterp_summand_homEquiv q
      intro J
      exact ⟨fun h => ⟨h1.some.comp h.some⟩, fun h => ⟨h2.some.comp h.some⟩⟩)
    wnuDesc_ar_le_three (by decide : wnuTriInterp.dom.ar ≤ 3)
  refine ⟨freeExpCompleteFinStruct wnuDesc_isFinite wnuTriInterp 3 4, hred.1,
    fun T k hk => ?_⟩
  exact (hred.2 T ⟨k, hk⟩).trans (hasMinionHom_wnuMinion_iff _ k (by omega))

/-- **Theorem `th:minor_identities_main` (2)(ii)** (`main.tex:327, 3122-3127`):
Deciding whether `Pol(K_3^4, B)` contains a WNU polymorphism of some arity `k ≥ 3` is
undecidable. -/
theorem undecidable_wnu_exists :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 4) =>
      ∃ (k : ℕ) (hk : 3 ≤ k),
        ∃ g : (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).IsWNU g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := wnu_tri_reduction
  intro hDec
  apply not_computablePred_triangles_hom
    (fun n => ⟨n + 5, by omega⟩) strictMono_add_five (fun n => by change 2 ≤ n + 5; omega)
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 3, by omega, (hfSpec T (n + 3) (by omega)).mp hn⟩
  · rintro ⟨k, hk, hg⟩
    refine ⟨k - 3, ?_⟩
    have hst : (⟨k - 3 + 5, by omega⟩ : ℕ+) = ⟨k + 2, by omega⟩ :=
      PNat.eq (by change k - 3 + 5 = k + 2; omega)
    dsimp only; rw [hst]
    exact (hfSpec T k hk).mpr hg

/-- **Theorem `th:minor_identities_main` (2)(iii)** (`main.tex:327, 3122-3127`):
Deciding whether `Pol(K_3^4, B)` contains WNU polymorphisms of all but finitely many arities
`k ≥ 3` is undecidable. -/
theorem undecidable_wnu_all_but_finitely_many :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 4) =>
      ∃ N : ℕ, ∀ (k : ℕ) (hk : 3 ≤ k), N ≤ k →
        ∃ g : (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).IsWNU g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := wnu_tri_reduction
  intro hDec
  apply not_computablePred_triangles_homEg (fun n => ⟨n + 5, by omega⟩) strictMono_add_five
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M + 3, fun k hk hge => ?_⟩
    have hst : (⟨k - 3 + 5, by omega⟩ : ℕ+) = ⟨k + 2, by omega⟩ :=
      PNat.eq (by change k - 3 + 5 = k + 2; omega)
    exact (hfSpec T k hk).mp (hst ▸ hM (k - 3) (by omega))
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => (hfSpec T (n + 3) (by omega)).mpr (hN (n + 3) (by omega) (by omega))⟩

/-- **Theorem `th:minor_identities_main` (2)(iv)** (`main.tex:327, 3122-3127`):
Deciding whether `Pol(K_3^4, B)` contains WNU polymorphisms of infinitely many arities `k ≥ 3` is
undecidable. -/
theorem undecidable_wnu_infinitely_many :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 4) =>
      ∀ N : ℕ, ∃ (k : ℕ) (hk : 3 ≤ k), N ≤ k ∧
        ∃ g : (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).Elem ⟨k, by omega⟩,
          (polMinion (completeStruct 3 4).toRelStruct B.toRelStruct).IsWNU g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := wnu_tri_reduction
  intro hDec
  apply not_computablePred_triangles_homIo (fun n => ⟨n + 5, by omega⟩) strictMono_add_five
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  constructor
  · intro hIo N
    obtain ⟨n, hnGe, hn⟩ := hIo N
    exact ⟨n + 3, by omega, by omega, (hfSpec T (n + 3) (by omega)).mp hn⟩
  · intro hInf M
    obtain ⟨k, hk, hge, hg⟩ := hInf (M + 3)
    refine ⟨k - 3, by omega, ?_⟩
    have hst : (⟨k - 3 + 5, by omega⟩ : ℕ+) = ⟨k + 2, by omega⟩ :=
      PNat.eq (by change k - 3 + 5 = k + 2; omega)
    dsimp only; rw [hst]
    exact (hfSpec T k hk).mpr hg

end WNUUndecidability

end Papers.arxiv_2504_04639
