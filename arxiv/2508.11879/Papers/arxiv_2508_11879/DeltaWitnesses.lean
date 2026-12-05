module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.DeltaTheorem

/-!
# Background and $\Phi$ Figure Witnesses and Literal Step-Condition Counterexample

Formalizes explicit witnesses for all figures and the literal step-condition counterexample from
Dennin (`arXiv:2508.11879`):
- `phiStepLiteral_counterexample`: refutes the literal step condition `phiStepLiteral` from
  `4_delta_bijection.tex:253` on `(P₀, p₀)` of Figure `fig:Phi_A`, showing that
  `(P₀, slide(P₀, p₀))` fails `(.A, 6)`-alignment even though
  `swap(P₀, slide(P₀, p₀)) = (P₁, p₁)` is `(.A, 6)`-aligned, so `phiStepLiteral` disagrees
  with `phiStep` and leaves `partZero` (violating Proposition `prop:phi props`(iii)).
- `fig_PhiA_witness`: verifies the full `Φ_A` trajectory `(P, p) → (P₀, p₀) → ⋯ → (P₃, p₃) → Q`
  of `fig:Phi_A` (`4_delta_bijection.tex:52-201`) and the strictly descending `Σ_{A,7}` chain of
  `fig:Sigma_A` (`4_delta_bijection.tex:487-616`).
- `fig_PhiB_witness`: verifies the full `Φ_B` trajectory `(P₀, p₀) → ⋯ → (P₃, p₃) → Q` of
  `fig:Phi_B` (`4_delta_bijection.tex:292-422`) and the strictly descending `Σ_{B,7}` chain of
  `fig:Sigma_B` (`4_delta_bijection.tex:701-836`) with cutoff row `clambda = 3`.
- `fig_pdExamples_witness`: verifies the two reduced pipe dreams (`31524`, `15342`) and the
  non-reduced pipe dream (`21534`, length `3 < 5`) of Figure `fig:pd examples`
  (`2_background.tex:66-107`).
- `fig_slideSwap_witness`: verifies `IsSlidable`, `slidePos`, `IsSwappable`, `swapTarget`, and
  `swapPD` for Figure `fig:slide swap` (`2_background.tex:145-191`, `w = 216543`), together with
  the literal third-panel mismatch (`215643` from omitting the crossing at `(0, 4)`).

## Main declarations

- `phiStepLiteral_counterexample`, `fig_PhiA_witness`, `fig_PhiB_witness`,
  `fig_pdExamples_witness`, `fig_slideSwap_witness`.

## Source correspondence

Corresponds to `2_background.tex` (`fig:pd examples` and
`fig:slide swap`) and `4_delta_bijection.tex` (`fig:Phi_A`,
`fig:Sigma_A`, `fig:Phi_B`, `fig:Sigma_B`, and line 253).

## Formalization Notes

- At `4_delta_bijection.tex:253`, the literal definition `phiStepLiteral` requires `slide(P, p)` to
  be `(*, k)`-aligned and swappable rather than requiring `slide(P, p)` to be swappable and
  `swap(slide(P, p))` to be `(*, k)`-aligned (`phiStep`). `phiStepLiteral_counterexample` refutes
  this literal phrasing on `(P₀, p₀)` of Figure `fig:Phi_A`.
- At `2_background.tex:174-185` (third panel of `fig:slide swap`), row 1 draws `1,0,1,1,0` instead
  of `1,0,1,1,1`, leaving `(0, 4)` (`(1, 5)` 1-indexed) as a bump and giving `215643` instead of
  the printed `216543`, whereas `swapPD` puts a cross at `(0, 4)` and preserves `216543`.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

section ComputablePipeHelpers

private def pipeExitFuel (n : ℕ) (crossList : List (ℕ × ℕ)) (wFn : Fin n → Fin n) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, c => (r + c, r + c + 1)
  | k + 1, r, c =>
    if r + c < n then
      let wL :=
        if 0 < c then (pipeExitFuel n crossList wFn k r (c - 1)).2
        else if h : r < n then (wFn ⟨r, h⟩).val else r
      if r + c + 1 < n then
        let sL := (pipeExitFuel n crossList wFn k (r + 1) c).1
        if (r, c) ∈ crossList then (sL, wL) else (wL, sL)
      else (wL, r + c + 1)
    else (r + c, r + c + 1)

private def northPipeList (n : ℕ) (crossList : List (ℕ × ℕ)) (wFn : Fin n → Fin n)
    (r c : ℕ) : ℕ :=
  (pipeExitFuel n crossList wFn (c + (n - r)) r c).1

private def eastPipeList (n : ℕ) (crossList : List (ℕ × ℕ)) (wFn : Fin n → Fin n)
    (r c : ℕ) : ℕ :=
  (pipeExitFuel n crossList wFn (c + (n - r)) r c).2

private def westPipeList (n : ℕ) (crossList : List (ℕ × ℕ)) (wFn : Fin n → Fin n)
    (r c : ℕ) : ℕ :=
  if 0 < c then eastPipeList n crossList wFn r (c - 1)
  else if h : r < n then (wFn ⟨r, h⟩).val else r

private def southPipeList (n : ℕ) (crossList : List (ℕ × ℕ)) (wFn : Fin n → Fin n)
    (r c : ℕ) : ℕ :=
  if r + c + 1 < n then northPipeList n crossList wFn (r + 1) c else r + c + 1

private lemma isCross_iff_mem_list {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    (hbound : ∀ p ∈ L, p.1 < n ∧ p.2 < n)
    (hfin : ∀ r c : Fin n, (r.val, c.val) ∈ L ↔ (r, c) ∈ D.crossings) (r c : ℕ) :
    (r, c) ∈ L ↔ isCross D (r, c) := by
  rw [isCross_iff]
  constructor
  · intro hm
    have hb := hbound (r, c) hm
    exact ⟨hb.1, hb.2, (hfin ⟨r, hb.1⟩ ⟨c, hb.2⟩).mp hm⟩
  · rintro ⟨hr, hc, hm⟩
    exact (hfin ⟨r, hr⟩ ⟨c, hc⟩).mpr hm

private lemma pipeExit_eq_fuel_aux {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) :
    ∀ k : ℕ, ∀ r c : ℕ, c + (n - r) ≤ k →
      northPipe D r c = (pipeExitFuel n L wFn k r c).1 ∧
      eastPipe D r c = (pipeExitFuel n L wFn k r c).2 := by
  intro k
  induction k with
  | zero =>
    intro r c hk
    have hge : n ≤ r + c := by omega
    exact ⟨northPipe_of_ge D hge, eastPipe_of_ge D hge⟩
  | succ k ih =>
    intro r c hk
    dsimp only [pipeExitFuel]
    by_cases hrc : r + c < n
    · rw [ite_eq_left hrc]
      have hwL : (if 0 < c then (pipeExitFuel n L wFn k r (c - 1)).2
            else if h : r < n then (wFn ⟨r, h⟩).val else r) = westPipe D r c := by
        by_cases hc : 0 < c
        · rw [ite_eq_left hc, ← (ih r (c - 1) (by omega)).2]
          have hc1 : c = (c - 1) + 1 := by omega
          conv_rhs => rw [hc1, westPipe_succ]
        · obtain rfl : c = 0 := by omega
          rw [ite_eq_right hc, dite_eq_left (by omega : r < n), westPipe_zero,
            ← hw ⟨r, by omega⟩]
      rw [hwL]
      by_cases hrc1 : r + c + 1 < n
      · rw [ite_eq_left hrc1]
        have hsL : (pipeExitFuel n L wFn k (r + 1) c).1 = southPipe D r c := by
          rw [← (ih (r + 1) c (by omega)).1, southPipe_eq_northPipe_succ]
        rw [hsL]
        by_cases hmem : (r, c) ∈ L
        · rw [ite_eq_left hmem]
          have hc_d := (hcL r c).mp hmem
          exact ⟨northPipe_eq_southPipe_of_isCross hc_d, eastPipe_eq_westPipe_of_isCross hc_d⟩
        · rw [ite_eq_right hmem]
          have hnc_d : ¬ isCross D (r, c) := fun h ↦ hmem ((hcL r c).mpr h)
          exact ⟨northPipe_eq_westPipe_of_not_isCross hnc_d,
            eastPipe_eq_southPipe_of_not_isCross hnc_d⟩
      · rw [ite_eq_right hrc1]
        have hnc_d : ¬ isCross D (r, c) := fun h ↦ hrc1 (isCross_lt_upper h)
        exact ⟨northPipe_eq_westPipe_of_not_isCross hnc_d,
          (eastPipe_eq_southPipe_of_not_isCross hnc_d).trans (southPipe_of_ge D (by omega))⟩
    · rw [ite_eq_right hrc]
      exact ⟨northPipe_of_ge D (by omega), eastPipe_of_ge D (by omega)⟩

private lemma northPipe_eq_list {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) (r c : ℕ) :
    northPipe D r c = northPipeList n L wFn r c :=
  (pipeExit_eq_fuel_aux hcL hw (c + (n - r)) r c le_rfl).1

private lemma eastPipe_eq_list {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) (r c : ℕ) :
    eastPipe D r c = eastPipeList n L wFn r c :=
  (pipeExit_eq_fuel_aux hcL hw (c + (n - r)) r c le_rfl).2

private lemma westPipe_eq_list {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) (r c : ℕ) :
    westPipe D r c = westPipeList n L wFn r c := by
  dsimp only [westPipeList]
  by_cases hc : 0 < c
  · rw [ite_eq_left hc, ← eastPipe_eq_list hcL hw]
    have hc1 : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hc1, westPipe_succ]
  · have hc0 : c = 0 := by omega
    rw [ite_eq_right hc, hc0, westPipe_zero]
    by_cases hr : r < n
    · rw [dite_eq_left hr]; exact hw ⟨r, hr⟩
    · rw [dite_eq_right hr, D.wirePerm_mem_symmSubgroup r (not_lt.mp hr)]

private lemma southPipe_eq_list {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) (r c : ℕ) :
    southPipe D r c = southPipeList n L wFn r c := by
  dsimp only [southPipeList]
  by_cases hrc : r + c + 1 < n
  · rw [ite_eq_left hrc, southPipe_eq_northPipe_succ, northPipe_eq_list hcL hw]
  · rw [ite_eq_right hrc, southPipe_of_ge D (by omega)]

private lemma permOf_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Bijective f)
    (i : ℕ) (hi : i < n) :
    (ofPermFin n (Equiv.ofBijective f hf) : Equiv.Perm ℕ) i = (f ⟨i, hi⟩).val := by
  rw [coe_ofPermFin, dite_eq_left hi]; rfl

private lemma permOf_inv_apply {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f)
    (x y : Fin n) (hxy : f y = x) :
    (((ofPermFin n (Equiv.ofBijective f hf))⁻¹ : SymmInf) : Equiv.Perm ℕ) x.val = y.val := by
  apply (ofPermFin n (Equiv.ofBijective f hf) : Equiv.Perm ℕ).injective
  have h1 : (ofPermFin n (Equiv.ofBijective f hf) : Equiv.Perm ℕ)
      ((((ofPermFin n (Equiv.ofBijective f hf))⁻¹ : SymmInf) : Equiv.Perm ℕ) x.val) =
      x.val := by simp
  rw [h1, permOf_apply f hf y.val y.isLt, hxy]

private lemma permOf_inv_apply' {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hxy : (f ⟨j, hj⟩).val = i) :
    (((ofPermFin n (Equiv.ofBijective f hf))⁻¹ : SymmInf) : Equiv.Perm ℕ) i = j :=
  permOf_inv_apply hf ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hxy)

private lemma isDominant_of_fin {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f)
    (h132 : ∀ a b c : Fin n, a < b → b < c → ¬ (f a < f c ∧ f c < f b)) :
    IsDominant (ofPermFin n (Equiv.ofBijective f hf)) := by
  have hmem := ofPermFin_mem_symmSubgroup n (Equiv.ofBijective f hf)
  rw [isDominant_iff_avoids132, avoids132_def]
  intro a b c hab hbc hpat
  by_cases hcn : c < n
  · rw [permOf_apply f hf a (by omega), permOf_apply f hf b (by omega),
      permOf_apply f hf c hcn] at hpat
    exact h132 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hcn⟩ hab hbc hpat
  · rw [hmem c (not_lt.mp hcn)] at hpat
    by_cases hbn : b < n
    · have := apply_lt_of_mem_symmSubgroup hmem hbn; omega
    · rw [hmem b (not_lt.mp hbn)] at hpat; omega

private lemma leftWeakLE_of_fin {n : ℕ} {f g : Fin n → Fin n} (hf : Function.Bijective f)
    (hg : Function.Bijective g) (hsub : ∀ a b : Fin n, a < b → f b < f a → g b < g a) :
    LeftWeakLE (ofPermFin n (Equiv.ofBijective f hf))
      (ofPermFin n (Equiv.ofBijective g hg)) := by
  have hfm := ofPermFin_mem_symmSubgroup n (Equiv.ofBijective f hf)
  have hgm := ofPermFin_mem_symmSubgroup n (Equiv.ofBijective g hg)
  rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hfm,
    inversionFinset_eq_filter_range hgm]
  intro ⟨a, b⟩ hab
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  rcases hab with ⟨⟨ha, hb⟩, hlt, hgt⟩
  rw [permOf_apply f hf a ha, permOf_apply f hf b hb] at hgt
  refine ⟨⟨ha, hb⟩, hlt, ?_⟩
  rw [permOf_apply g hg a ha, permOf_apply g hg b hb]
  exact hsub ⟨a, ha⟩ ⟨b, hb⟩ hlt hgt

private lemma coxeterLength_ofPermFin' {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f) :
    coxeterLength (ofPermFin n (Equiv.ofBijective f hf)) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1).card := by
  have hfm := ofPermFin_mem_symmSubgroup n (Equiv.ofBijective f hf)
  rw [coxeterLength_def, inversionFinset_eq_filter_range hfm]
  refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)⟩,
      ⟨p.2, (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)⟩))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hlt, hgt⟩
    rw [permOf_apply f hf _ h1, permOf_apply f hf _ h2] at hgt
    exact ⟨hlt, hgt⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.1.val, q.2.val), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rw [permOf_apply f hf q.1.val q.1.isLt, permOf_apply f hf q.2.val q.2.isLt]
    exact ⟨⟨q.1.isLt, q.2.isLt⟩, hq⟩

private lemma wirePerm_of_reading {n : ℕ} {D : PipeDream n} {L : List ℕ}
    (hread : D.readingWord = L) (hL : ∀ r ∈ L, r + 1 < n) {f : Fin n → Fin n}
    (hf : Function.Bijective f)
    (hfin : ∀ x : Fin n, (wordProd L : Equiv.Perm ℕ) x.val = (f x).val) :
    D.wirePerm = ofPermFin n (Equiv.ofBijective f hf) := by
  have hfm := ofPermFin_mem_symmSubgroup n (Equiv.ofBijective f hf)
  have hwm : wordProd L ∈ symmSubgroup n := wordProd_mem_symmSubgroup hL
  rw [D.wirePerm_eq_wordProd_readingWord, hread]
  ext i
  by_cases hi : i < n
  · rw [permOf_apply f hf i hi]; exact hfin ⟨i, hi⟩
  · rw [hwm i (not_lt.mp hi), hfm i (not_lt.mp hi)]

private lemma mem_inversionFinset_inv_fin {n : ℕ} {w : SymmInf} {f : Fin n → Fin n}
    (hf : Function.Bijective f) (hw : w = ofPermFin n (Equiv.ofBijective f hf))
    {a b x y : Fin n} (hax : f x = a) (hby : f y = b) (hab : a < b) (hxy : y < x) :
    (a.val, b.val) ∈ inversionFinset w⁻¹ := by
  rw [mem_inversionFinset_iff]
  refine ⟨hab, ?_⟩
  rw [hw, permOf_inv_apply hf a x hax, permOf_inv_apply hf b y hby]
  exact hxy

private lemma not_mem_inversionFinset_inv_fin {n : ℕ} {w : SymmInf} {f : Fin n → Fin n}
    (hf : Function.Bijective f) (hw : w = ofPermFin n (Equiv.ofBijective f hf))
    {a b x y : Fin n} (hax : f x = a) (hby : f y = b) (hxy : x ≤ y) :
    (a.val, b.val) ∉ inversionFinset w⁻¹ := by
  intro hmem
  have hinv := (mem_inversionFinset_iff.mp hmem).2
  dsimp only at hinv
  rw [hw, permOf_inv_apply hf a x hax, permOf_inv_apply hf b y hby] at hinv
  omega

private lemma isNorthwestOfPipe_fin {n : ℕ} {D : PipeDream n} {f : Fin n → Fin n}
    (hf : Function.Bijective f) (hw : D.wirePerm = ofPermFin n (Equiv.ofBijective f hf))
    {k : Fin n} {yk : Fin n} (hyk : f yk = k) {r c c0 : ℕ} (hr : r ≤ yk.val)
    (hc : c ≤ c0) (hnorth : northPipe D r c0 = k.val) :
    IsNorthwestOfPipe D k.val (r, c) := by
  rw [isNorthwestOfPipe_iff]
  refine ⟨?_, ?_⟩
  · rw [hw, permOf_inv_apply hf k yk hyk]; exact hr
  · rw [← eq_enterCol_of_northPipe_eq hnorth]; exact hc

private lemma not_isCross_fin {n : ℕ} {D : PipeDream n} {r c : ℕ} (hr : r < n) (hc : c < n)
    (hmem : (⟨r, hr⟩, ⟨c, hc⟩) ∉ D.crossings) : ¬ isCross D (r, c) :=
  fun h ↦ hmem ((isCross_iff D (r, c)).mp h).2.2

private lemma slidePos_fin {n : ℕ} {D : PipeDream n} {L : List (ℕ × ℕ)}
    {wFn : Fin n → Fin n} (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val) {r c c' : ℕ}
    {a : ℕ} (hsl : IsSlidable D (r, c))
    (hwa : westPipeList n L wFn r c = a)
    (hsa : southPipeList n L wFn r c' = a) :
    slidePos D (r, c) = (r, c') := by
  have hs_eq : southPipe D (slidePos D (r, c)).1 (slidePos D (r, c)).2 = southPipe D r c' := by
    rw [southPipe_slidePos hsl, westPipe_eq_list hcL hw, hwa, southPipe_eq_list hcL hw, hsa]
  rw [slidePos_fst] at hs_eq
  exact Prod.ext (slidePos_fst D (r, c)) (southPipe_injective_in_row D r hs_eq)

private lemma swapTarget_fin {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {L : List (ℕ × ℕ)} {wFn : Fin n → Fin n}
    (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : ∀ r : Fin n, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFn r).val)
    {p q : ℕ × ℕ} (hq : isCross D q) {a b a' b' : ℕ}
    (hpa : westPipeList n L wFn p.1 p.2 = a)
    (hpb : southPipeList n L wFn p.1 p.2 = b)
    (hqa : westPipeList n L wFn q.1 q.2 = a')
    (hqb : southPipeList n L wFn q.1 q.2 = b')
    (hsym : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) :
    swapTarget D p = q := by
  rw [swapTarget_def, westPipe_eq_list hcL hw, southPipe_eq_list hcL hw, hpa, hpb]
  refine (eq_crossingPos_of_isReduced hred hq ?_).symm
  rw [westPipe_eq_list hcL hw, southPipe_eq_list hcL hw, hqa, hqb]
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

private lemma swapPD_eq_fin {n : ℕ} {D Q : PipeDream n} {p₀ q₀ : Fin n × Fin n}
    (hb : ¬ isCross D (p₀.1.val, p₀.2.val)) (hp : p₀.1.val + p₀.2.val + 1 < n)
    (hst : swapTarget D (p₀.1.val, p₀.2.val) = (q₀.1.val, q₀.2.val))
    (hq : q₀ ∈ D.crossings) (hne : p₀ ≠ q₀)
    (hcross : ∀ x : Fin n × Fin n,
      (x = p₀ ∨ (x ≠ q₀ ∧ x ∈ D.crossings)) ↔ x ∈ Q.crossings) :
    swapPD D (p₀.1.val, p₀.2.val) = Q := by
  have hq_c : isCross D (swapTarget D (p₀.1.val, p₀.2.val)) :=
    hst ▸ (isCross_iff D _).mpr ⟨q₀.1.isLt, q₀.2.isLt, hq⟩
  have hp_ne : (p₀.1.val, p₀.2.val) ≠ swapTarget D (p₀.1.val, p₀.2.val) := fun h ↦
    hne (Prod.ext (Fin.ext (congrArg Prod.fst (h.trans hst)))
      (Fin.ext (congrArg Prod.snd (h.trans hst))))
  rw [swapPD_eq_toggle_q_p D hb hp hq_c hp_ne]
  have hq_eq : (⟨(swapTarget D (p₀.1.val, p₀.2.val)).1,
      ((isCross_iff D _).mp hq_c).1⟩,
    ⟨(swapTarget D (p₀.1.val, p₀.2.val)).2,
      ((isCross_iff D _).mp hq_c).2.1⟩) = q₀ :=
    Prod.ext (Fin.ext (congrArg Prod.fst hst)) (Fin.ext (congrArg Prod.snd hst))
  have hp0_eq : (⟨p₀.1.val, by omega⟩, ⟨p₀.2.val, by omega⟩) = p₀ :=
    Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  have htg : ∀ (R : PipeDream n) {a b : Fin n × Fin n} (_ : a = b)
      (ha : a.1.val + a.2.val + 1 < n) (hb' : b.1.val + b.2.val + 1 < n),
      toggleCross R a ha = toggleCross R b hb' := by
    rintro R a _ rfl ha hb'; rfl
  have hq_in : q₀ ∈ D.crossings := hq
  have hp_not : p₀ ∉ (toggleCross D q₀ (D.mem_upper q₀ hq)).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq_in]
    intro hm
    exact hb ((isCross_iff D _).mpr ⟨p₀.1.isLt, p₀.2.isLt, Finset.mem_of_mem_erase hm⟩)
  rw [htg D hq_eq (isCross_lt_upper hq_c) (D.mem_upper q₀ hq),
    htg (toggleCross D q₀ (D.mem_upper q₀ hq)) hp0_eq hp (by exact hp)]
  ext x
  rw [crossings_toggleCross, ite_eq_right hp_not, crossings_toggleCross,
    ite_eq_left hq_in, Finset.mem_insert, Finset.mem_erase]
  exact hcross x

private lemma phiTermIdx_eq_three {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ} (hal0 : IsAligned π kind k D p)
    (hal1 : IsAligned π kind k (phiSeq π kind k D p 1).1 (phiSeq π kind k D p 1).2)
    (hal2 : IsAligned π kind k (phiSeq π kind k D p 2).1 (phiSeq π kind k D p 2).2)
    (hnal3 : ¬ IsAligned π kind k (phiSeq π kind k D p 3).1 (phiSeq π kind k D p 3).2) :
    phiTermIdx π kind k D p = 3 := by
  have hspec := phiTermIdx_spec hπ hπn hred hwπ hal0
  have hm1 : 1 ≤ phiTermIdx π kind k D p := hspec.1
  have hle3 : phiTermIdx π kind k D p ≤ 3 := by
    by_contra! hgt
    exact hnal3 (hspec.2.2.1 3 hgt)
  have hnot : ¬ IsAligned π kind k
      (phiSeq π kind k D p (phiTermIdx π kind k D p)).1
      (phiSeq π kind k D p (phiTermIdx π kind k D p)).2 := by
    rw [← phiEnd_def]; exact hspec.2.1
  have hm_ne1 : phiTermIdx π kind k D p ≠ 1 := fun h1 ↦ by rw [h1] at hnot; exact hnot hal1
  have hm_ne2 : phiTermIdx π kind k D p ≠ 2 := fun h2 ↦ by rw [h2] at hnot; exact hnot hal2
  omega

end ComputablePipeHelpers

section PhiAWitnesses

private def wFnPhiA : Fin 7 → Fin 7 := ![1, 0, 2, 5, 6, 4, 3]
private lemma wFnPhiA_bij : Function.Bijective wFnPhiA := by decide

private def pdPhiA_P : PipeDream 7 where
  crossings := {(0, 0), (0, 4), (1, 4), (2, 1), (3, 1), (4, 1)}
  mem_upper := by decide

private def pdPhiA_P_list : List (ℕ × ℕ) :=
  [(0, 0), (0, 4), (1, 4), (2, 1), (3, 1), (4, 1)]

private lemma pdPhiA_P_list_spec (r c : ℕ) :
    (r, c) ∈ pdPhiA_P_list ↔ isCross pdPhiA_P (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdPhiA_P0 : PipeDream 7 where
  crossings := {(0, 0), (0, 4), (2, 1), (2, 3), (3, 1), (4, 1)}
  mem_upper := by decide

private def pdPhiA_P0_list : List (ℕ × ℕ) :=
  [(0, 0), (0, 4), (2, 1), (2, 3), (3, 1), (4, 1)]

private lemma pdPhiA_P0_list_spec (r c : ℕ) :
    (r, c) ∈ pdPhiA_P0_list ↔ isCross pdPhiA_P0 (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdPhiA_P1 : PipeDream 7 where
  crossings := {(0, 0), (1, 3), (2, 1), (2, 3), (3, 1), (4, 1)}
  mem_upper := by decide

private def pdPhiA_P1_list : List (ℕ × ℕ) :=
  [(0, 0), (1, 3), (2, 1), (2, 3), (3, 1), (4, 1)]

private lemma pdPhiA_P1_list_spec (r c : ℕ) :
    (r, c) ∈ pdPhiA_P1_list ↔ isCross pdPhiA_P1 (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdPhiA_Q : PipeDream 7 where
  crossings := {(0, 0), (0, 2), (1, 3), (2, 1), (2, 3), (3, 1), (4, 1)}
  mem_upper := by decide

private lemma pdPhiA_P_wirePerm :
    pdPhiA_P.wirePerm = ofPermFin 7 (Equiv.ofBijective wFnPhiA wFnPhiA_bij) := by
  refine wirePerm_of_reading (by decide : pdPhiA_P.readingWord = [4, 0, 5, 3, 4, 5])
    (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h) wFnPhiA_bij
    (fun x ↦ by
      simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
        Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
      revert x; dsimp only [wFnPhiA]; decide)

private lemma pdPhiA_P_isReduced : pdPhiA_P.IsReduced := by
  rw [pdPhiA_P.isReduced_iff_card_eq_coxeterLength, pdPhiA_P_wirePerm,
    coxeterLength_ofPermFin' wFnPhiA_bij]
  decide

private lemma pdPhiA_swapP :
    swapTarget pdPhiA_P (2, 3) = (1, 4) ∧
    swapPD pdPhiA_P (2, 3) = pdPhiA_P0 := by
  have hw : ∀ r : Fin 7, (pdPhiA_P.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hst : swapTarget pdPhiA_P (2, 3) = (1, 4) :=
    swapTarget_fin pdPhiA_P_isReduced pdPhiA_P_list_spec hw
      ((isCross_iff pdPhiA_P (1, 4)).mpr ⟨by omega, by omega, by decide⟩)
      (a := 6) (b := 4) (a' := 6) (b' := 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩)
  refine ⟨hst, swapPD_eq_fin (p₀ := (2, 3)) (q₀ := (1, 4))
    (not_isCross_fin (by omega) (by omega) (by decide)) (by decide) hst (by decide) (by decide)
    (fun x ↦ by revert x; decide)⟩

private lemma pdPhiA_P0_wirePerm :
    pdPhiA_P0.wirePerm = ofPermFin 7 (Equiv.ofBijective wFnPhiA wFnPhiA_bij) := by
  rw [← pdPhiA_swapP.2, (swapPD_spec pdPhiA_P_isReduced ?_).2.2.2.1, pdPhiA_P_wirePerm]
  rw [isSwappable_def]
  refine ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
  have hw : ∀ r : Fin 7, (pdPhiA_P.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P_wirePerm, permOf_apply _ _ r.val r.isLt]
  rw [westPipe_eq_list pdPhiA_P_list_spec hw, southPipe_eq_list pdPhiA_P_list_spec hw,
    (by decide : westPipeList 7 pdPhiA_P_list wFnPhiA 2 3 = 6),
    (by decide : southPipeList 7 pdPhiA_P_list wFnPhiA 2 3 = 4)]
  exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P_wirePerm
    (a := 4) (b := 6) (x := 5) (y := 4) (by decide) (by decide) (by decide) (by decide)

private lemma pdPhiA_P0_isReduced : pdPhiA_P0.IsReduced := by
  rw [pdPhiA_P0.isReduced_iff_card_eq_coxeterLength, pdPhiA_P0_wirePerm,
    coxeterLength_ofPermFin' wFnPhiA_bij]
  decide

private lemma pdPhiA_P0_aligned :
    IsAligned (longestPerm 6) .A 6 pdPhiA_P0 (1, 4) ∧
    slidePos pdPhiA_P0 (1, 4) = (1, 3) ∧
    IsSwappable pdPhiA_P0 (1, 3) ∧
    swapTarget pdPhiA_P0 (1, 3) = (0, 4) ∧
    swapPD pdPhiA_P0 (1, 3) = pdPhiA_P1 := by
  have hw0 : ∀ r : Fin 7, (pdPhiA_P0.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P0_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hal0 : IsAligned (longestPerm 6) .A 6 pdPhiA_P0 (1, 4) := by
    refine (isAligned_def _ .A 6 pdPhiA_P0 (1, 4)).mpr
      ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_, ?_⟩
    · exact isNorthwestOfPipe_fin wFnPhiA_bij pdPhiA_P0_wirePerm (k := 6) (yk := 4)
        (by decide) (by omega) (by decide)
        ((northPipe_eq_list pdPhiA_P0_list_spec hw0 1 5).trans (by decide))
    · rw [westPipe_eq_list pdPhiA_P0_list_spec hw0,
        (by decide : westPipeList 7 pdPhiA_P0_list wFnPhiA 1 4 = 4)]
      exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P0_wirePerm
        (a := 4) (b := 6) (x := 5) (y := 4) (by decide) (by decide) (by decide) (by decide)
  have hsl0 : slidePos pdPhiA_P0 (1, 4) = (1, 3) :=
    slidePos_fin pdPhiA_P0_list_spec hw0 (a := 4)
      (isAligned_isSlidable (isDominant_longestPerm 6) hal0) (by decide) (by decide)
  have hsw : IsSwappable pdPhiA_P0 (1, 3) := by
    refine (isSwappable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
    rw [westPipe_eq_list pdPhiA_P0_list_spec hw0, southPipe_eq_list pdPhiA_P0_list_spec hw0,
      (by decide : westPipeList 7 pdPhiA_P0_list wFnPhiA 1 3 = 5),
      (by decide : southPipeList 7 pdPhiA_P0_list wFnPhiA 1 3 = 4)]
    exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P0_wirePerm
      (a := 4) (b := 5) (x := 5) (y := 3) (by decide) (by decide) (by decide) (by decide)
  have hst : swapTarget pdPhiA_P0 (1, 3) = (0, 4) :=
    swapTarget_fin pdPhiA_P0_isReduced pdPhiA_P0_list_spec hw0
      ((isCross_iff pdPhiA_P0 (0, 4)).mpr ⟨by omega, by omega, by decide⟩)
      (a := 5) (b := 4) (a' := 5) (b' := 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩)
  have hsp : swapPD pdPhiA_P0 (1, 3) = pdPhiA_P1 :=
    swapPD_eq_fin (p₀ := (1, 3)) (q₀ := (0, 4)) (not_isCross_fin (by omega) (by omega) (by decide))
      (by decide) hst (by decide) (by decide) (fun x ↦ by revert x; decide)
  exact ⟨hal0, hsl0, hsw, hst, hsp⟩

private lemma pdPhiA_P1_wirePerm :
    pdPhiA_P1.wirePerm = ofPermFin 7 (Equiv.ofBijective wFnPhiA wFnPhiA_bij) := by
  rw [← pdPhiA_P0_aligned.2.2.2.2,
    (swapPD_spec pdPhiA_P0_isReduced pdPhiA_P0_aligned.2.2.1).2.2.2.1, pdPhiA_P0_wirePerm]

private lemma pdPhiA_P1_isReduced : pdPhiA_P1.IsReduced := by
  rw [← pdPhiA_P0_aligned.2.2.2.2]
  exact (swapPD_spec pdPhiA_P0_isReduced pdPhiA_P0_aligned.2.2.1).2.2.2.2.1

private lemma pdPhiA_steps_123 :
    IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 4) ∧
    phiStep (longestPerm 6) .A 6 pdPhiA_P0 (1, 4) = (pdPhiA_P1, (0, 4)) ∧
    phiStep (longestPerm 6) .A 6 pdPhiA_P1 (0, 4) = (pdPhiA_P1, (0, 3)) ∧
    IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 3) ∧
    phiStep (longestPerm 6) .A 6 pdPhiA_P1 (0, 3) = (pdPhiA_P1, (0, 2)) ∧
    ¬ IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 2) ∧
    insertCross pdPhiA_P1 (0, 2) = pdPhiA_Q := by
  have hw1 : ∀ r : Fin 7, (pdPhiA_P1.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P1_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hal1 : IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 4) := by
    refine (isAligned_def _ .A 6 pdPhiA_P1 (0, 4)).mpr
      ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_, ?_⟩
    · exact isNorthwestOfPipe_fin wFnPhiA_bij pdPhiA_P1_wirePerm (k := 6) (yk := 4)
        (by decide) (by omega) (by decide)
        ((northPipe_eq_list pdPhiA_P1_list_spec hw1 0 6).trans (by decide))
    · rw [westPipe_eq_list pdPhiA_P1_list_spec hw1,
        (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 4 = 4)]
      exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P1_wirePerm
        (a := 4) (b := 6) (x := 5) (y := 4) (by decide) (by decide) (by decide) (by decide)
  have hst0 : phiStep (longestPerm 6) .A 6 pdPhiA_P0 (1, 4) = (pdPhiA_P1, (0, 4)) := by
    rw [phiStep_def, pdPhiA_P0_aligned.2.1, ite_eq_left ⟨pdPhiA_P0_aligned.2.2.1,
      by rw [pdPhiA_P0_aligned.2.2.2.1, pdPhiA_P0_aligned.2.2.2.2]; exact hal1⟩,
      pdPhiA_P0_aligned.2.2.2.1, pdPhiA_P0_aligned.2.2.2.2]
  have hsl1 : slidePos pdPhiA_P1 (0, 4) = (0, 3) :=
    slidePos_fin pdPhiA_P1_list_spec hw1 (a := 4)
      (isAligned_isSlidable (isDominant_longestPerm 6) hal1) (by decide) (by decide)
  have hnsw1 : ¬ IsAligned (longestPerm 6) .A 6 (swapPD pdPhiA_P1 (0, 3))
      (swapTarget pdPhiA_P1 (0, 3)) := by
    have hsw03 : IsSwappable pdPhiA_P1 (0, 3) := by
      refine (isSwappable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
      rw [westPipe_eq_list pdPhiA_P1_list_spec hw1, southPipe_eq_list pdPhiA_P1_list_spec hw1,
        (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 3 = 3),
        (by decide : southPipeList 7 pdPhiA_P1_list wFnPhiA 0 3 = 4)]
      exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P1_wirePerm
        (a := 3) (b := 4) (x := 6) (y := 5) (by decide) (by decide) (by decide) (by decide)
    have hst03 : swapTarget pdPhiA_P1 (0, 3) = (4, 1) :=
      swapTarget_fin pdPhiA_P1_isReduced pdPhiA_P1_list_spec hw1
        ((isCross_iff pdPhiA_P1 (4, 1)).mpr ⟨by omega, by omega, by decide⟩)
        (a := 3) (b := 4) (a' := 4) (b' := 3) (by decide) (by decide) (by decide) (by decide)
        (Or.inr ⟨rfl, rfl⟩)
    intro hal_sw
    have hnw := ((isAligned_def _ .A 6 _ _).mp hal_sw).2.1
    rw [hst03] at hnw
    have hnw' := (isNorthwestOfPipe_swapPD_iff_of_ne pdPhiA_P1_isReduced hsw03 (k := 6)
      (by rw [westPipe_eq_list pdPhiA_P1_list_spec hw1,
        (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 3 = 3)]; omega)
      (by rw [southPipe_eq_list pdPhiA_P1_list_spec hw1,
        (by decide : southPipeList 7 pdPhiA_P1_list wFnPhiA 0 3 = 4)]; omega)
      (4, 1)).mp hnw
    have hn6 : northPipe pdPhiA_P1 4 0 = 6 :=
      (northPipe_eq_list pdPhiA_P1_list_spec hw1 4 0).trans (by decide)
    have hcol : 1 ≤ enterCol pdPhiA_P1 6 4 := ((isNorthwestOfPipe_iff pdPhiA_P1 6 (4, 1)).mp hnw').2
    rw [← eq_enterCol_of_northPipe_eq hn6] at hcol
    omega
  have hst1 : phiStep (longestPerm 6) .A 6 pdPhiA_P1 (0, 4) = (pdPhiA_P1, (0, 3)) := by
    rw [phiStep_def, hsl1, ite_eq_right (fun h ↦ hnsw1 h.2)]
  have hal2 : IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 3) := by
    refine (isAligned_def _ .A 6 pdPhiA_P1 (0, 3)).mpr
      ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_, ?_⟩
    · exact isNorthwestOfPipe_fin wFnPhiA_bij pdPhiA_P1_wirePerm (k := 6) (yk := 4)
        (by decide) (by omega) (by decide)
        ((northPipe_eq_list pdPhiA_P1_list_spec hw1 0 6).trans (by decide))
    · rw [westPipe_eq_list pdPhiA_P1_list_spec hw1,
        (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 3 = 3)]
      exact mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P1_wirePerm
        (a := 3) (b := 6) (x := 6) (y := 4) (by decide) (by decide) (by decide) (by decide)
  have hsl2 : slidePos pdPhiA_P1 (0, 3) = (0, 2) :=
    slidePos_fin pdPhiA_P1_list_spec hw1 (a := 3)
      (isAligned_isSlidable (isDominant_longestPerm 6) hal2) (by decide) (by decide)
  have hnsw2 : ¬ IsSwappable pdPhiA_P1 (0, 2) := by
    intro hsw
    have hinv := ((isSwappable_def _ _).mp hsw).2
    rw [westPipe_eq_list pdPhiA_P1_list_spec hw1, southPipe_eq_list pdPhiA_P1_list_spec hw1,
      (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 2 = 2),
      (by decide : southPipeList 7 pdPhiA_P1_list wFnPhiA 0 2 = 3)] at hinv
    exact not_mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P1_wirePerm
      (a := 2) (b := 3) (x := 2) (y := 6) (by decide) (by decide) (by omega) hinv
  have hst2 : phiStep (longestPerm 6) .A 6 pdPhiA_P1 (0, 3) = (pdPhiA_P1, (0, 2)) := by
    rw [phiStep_def, hsl2, ite_eq_right (fun h ↦ hnsw2 h.1)]
  have hnal3 : ¬ IsAligned (longestPerm 6) .A 6 pdPhiA_P1 (0, 2) := by
    intro hal
    have hinv := ((isAligned_def _ .A 6 _ _).mp hal).2.2
    rw [westPipe_eq_list pdPhiA_P1_list_spec hw1,
      (by decide : westPipeList 7 pdPhiA_P1_list wFnPhiA 0 2 = 2)] at hinv
    exact not_mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P1_wirePerm
      (a := 2) (b := 6) (x := 2) (y := 4) (by decide) (by decide) (by omega) hinv
  have hq_eq : insertCross pdPhiA_P1 (0, 2) = pdPhiA_Q := by
    ext x
    rw [insertCross_eq_toggleCross pdPhiA_P1
      (not_isCross_fin (by omega) (by omega) (by decide)) (by omega),
      crossings_toggleCross, ite_eq_right (by decide)]
    revert x; decide
  exact ⟨hal1, hst0, hst1, hal2, hst2, hnal3, hq_eq⟩

/-- Counterexample to the literal step condition (`4_delta_bijection.tex:253`) on `(P₀, p₀)` from
Figure `fig:Phi_A`: all standing hypotheses hold (`π = longestPerm 6` dominant, `w ≤_L π`,
`P₀ ∈ reducedPipeDreams 7 w`, `(P₀, p₀)` is `(.A, 6)`-aligned), `slidePos P₀ p₀ = (1, 3)` fails
`(.A, 6)`-alignment even though it is swappable and `swap(slide(P₀, p₀)) = (P₁, (0, 4))` is
`(.A, 6)`-aligned; hence `phiStepLiteral` disagrees with `phiStep`, is neither `(.A, 6)`-aligned
nor in `partZero 7 π w` (violating Proposition `prop:phi props`(iii)). -/
theorem phiStepLiteral_counterexample :
    let wFn : Fin 7 → Fin 7 := ![1, 0, 2, 5, 6, 4, 3]
    have hwBij : Function.Bijective wFn := by decide
    let w := ofPermFin 7 (Equiv.ofBijective wFn hwBij)
    let π := longestPerm 6
    let P₀ : PipeDream 7 := {
      crossings := {(0, 0), (0, 4), (2, 1), (2, 3), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    let p₀ : ℕ × ℕ := (1, 4)
    IsDominant π ∧ π ∈ symmSubgroup 7 ∧ LeftWeakLE w π ∧ P₀ ∈ reducedPipeDreams 7 w ∧
      IsAligned π .A 6 P₀ p₀ ∧
      ¬ IsAligned π .A 6 P₀ (slidePos P₀ p₀) ∧
      phiStepLiteral π .A 6 P₀ p₀ ≠ phiStep π .A 6 P₀ p₀ ∧
      ¬ IsAligned π .A 6 (phiStepLiteral π .A 6 P₀ p₀).1 (phiStepLiteral π .A 6 P₀ p₀).2 ∧
      phiStepLiteral π .A 6 P₀ p₀ ∉ partZero 7 π w := by
  intro wFn hwBij w π P₀ p₀
  have hw_eq : w = ofPermFin 7 (Equiv.ofBijective wFnPhiA wFnPhiA_bij) := rfl
  have hP0_eq : P₀ = pdPhiA_P0 := rfl
  have hπdom : IsDominant π := isDominant_longestPerm 6
  have hπ7 : π ∈ symmSubgroup 7 := longestPerm_mem_symmSubgroup 6
  have hwm : w ∈ symmSubgroup 7 := ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective wFn hwBij)
  have hwπ : LeftWeakLE w π := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hwm,
      inversionFinset_eq_filter_range hπ7]
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
    refine ⟨hij.1, hij.2.1, ?_⟩
    rw [longestPerm_apply_of_le (n := 6) (by omega), longestPerm_apply_of_le (n := 6) (by omega)]
    omega
  have hw0 : ∀ r : Fin 7, (pdPhiA_P0.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P0_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hnal' : ¬ IsAligned π .A 6 P₀ (slidePos P₀ p₀) := by
    rw [hP0_eq, pdPhiA_P0_aligned.2.1]
    intro hal
    have hinv := ((isAligned_def _ .A 6 _ _).mp hal).2.2
    rw [westPipe_eq_list pdPhiA_P0_list_spec hw0,
      (by decide : westPipeList 7 pdPhiA_P0_list wFnPhiA 1 3 = 5)] at hinv
    exact not_mem_inversionFinset_inv_fin wFnPhiA_bij pdPhiA_P0_wirePerm
      (a := 5) (b := 6) (x := 3) (y := 4) (by decide) (by decide) (by omega) hinv
  have hlit : phiStepLiteral π .A 6 P₀ p₀ = (P₀, (1, 3)) := by
    rw [phiStepLiteral_def, ite_eq_right (fun h ↦ hnal' h.2), hP0_eq, pdPhiA_P0_aligned.2.1]
  have hne : phiStepLiteral π .A 6 P₀ p₀ ≠ phiStep π .A 6 P₀ p₀ := by
    rw [hlit, hP0_eq, pdPhiA_steps_123.2.1]
    intro h
    have h1 := congrArg (fun x : PipeDream 7 × (ℕ × ℕ) ↦ x.2.1) h
    simp at h1
  have hnot_al_lit :
      ¬ IsAligned π .A 6 (phiStepLiteral π .A 6 P₀ p₀).1 (phiStepLiteral π .A 6 P₀ p₀).2 := by
    rwa [hlit, hP0_eq, ← pdPhiA_P0_aligned.2.1]
  have hnot_p0 : phiStepLiteral π .A 6 P₀ p₀ ∉ partZero 7 π w := by
    rw [hlit, hP0_eq]
    intro h0
    have hinv := (mem_inversionFinset_iff.mp (mem_partZero_iff.mp h0).2).1
    dsimp only at hinv
    rw [westPipe_eq_list pdPhiA_P0_list_spec hw0, southPipe_eq_list pdPhiA_P0_list_spec hw0,
      (by decide : westPipeList 7 pdPhiA_P0_list wFnPhiA 1 3 = 5),
      (by decide : southPipeList 7 pdPhiA_P0_list wFnPhiA 1 3 = 4)] at hinv
    omega
  exact ⟨hπdom, hπ7, hwπ,
    hP0_eq ▸ hw_eq ▸ mem_reducedPipeDreams_iff.mpr ⟨pdPhiA_P0_isReduced, pdPhiA_P0_wirePerm⟩,
    hP0_eq ▸ pdPhiA_P0_aligned.1, hnal', hne, hnot_al_lit, hnot_p0⟩

/-- Explicit witness for Figures `fig:Phi_A` (`4_delta_bijection.tex:52-201`) and `fig:Sigma_A`
(`4_delta_bijection.tex:487-616`): `(P, (2, 3)) ∈ partA 7 π w`, `phiA π P (2, 3) = Q` with
`(P₀, p₀) → (P₁, p₁) → (P₂, p₂) → (P₃, p₃)` via `phiStep` and `Q.wirePerm = swapPerm 2 3 * w`,
and strict inclusions `Σ_A(P₃, p₃) ⊂ Σ_A(P₂, p₂) ⊂ Σ_A(P₁, p₁) ⊂ Σ_A(P₀, p₀)`. -/
theorem fig_PhiA_witness :
    let wFn : Fin 7 → Fin 7 := ![1, 0, 2, 5, 6, 4, 3]
    have hwBij : Function.Bijective wFn := by decide
    let w := ofPermFin 7 (Equiv.ofBijective wFn hwBij)
    let π := longestPerm 6
    let P : PipeDream 7 := {
      crossings := {(0, 0), (0, 4), (1, 4), (2, 1), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    let p : ℕ × ℕ := (2, 3)
    let P₀ : PipeDream 7 := {
      crossings := {(0, 0), (0, 4), (2, 1), (2, 3), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    let p₀ : ℕ × ℕ := (1, 4)
    let P₁ : PipeDream 7 := {
      crossings := {(0, 0), (1, 3), (2, 1), (2, 3), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    let p₁ : ℕ × ℕ := (0, 4)
    let p₂ : ℕ × ℕ := (0, 3)
    let p₃ : ℕ × ℕ := (0, 2)
    let Q : PipeDream 7 := {
      crossings := {(0, 0), (0, 2), (1, 3), (2, 1), (2, 3), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    (P, p) ∈ partA 7 π w ∧
      swapPD P p = P₀ ∧ swapTarget P p = p₀ ∧
      phiStep π .A 6 P₀ p₀ = (P₁, p₁) ∧
      phiStep π .A 6 P₁ p₁ = (P₁, p₂) ∧
      phiStep π .A 6 P₁ p₂ = (P₁, p₃) ∧
      phiEnd π .A 6 P₀ p₀ = (P₁, p₃) ∧
      phiA π P p = Q ∧ Q.wirePerm = swapPerm 2 3 * w ∧
      sigmaRegion π .A 6 P₁ p₃ ⊂ sigmaRegion π .A 6 P₁ p₂ ∧
      sigmaRegion π .A 6 P₁ p₂ ⊂ sigmaRegion π .A 6 P₁ p₁ ∧
      sigmaRegion π .A 6 P₁ p₁ ⊂ sigmaRegion π .A 6 P₀ p₀ := by
  intro wFn hwBij w π P p P₀ p₀ P₁ p₁ p₂ p₃ Q
  have hw_eq : w = ofPermFin 7 (Equiv.ofBijective wFnPhiA wFnPhiA_bij) := rfl
  have hP_eq : P = pdPhiA_P := rfl
  have hP0_eq : P₀ = pdPhiA_P0 := rfl
  have hP1_eq : P₁ = pdPhiA_P1 := rfl
  have hQ_eq : Q = pdPhiA_Q := rfl
  have hπdom : IsDominant π := isDominant_longestPerm 6
  have hπ7 : π ∈ symmSubgroup 7 := longestPerm_mem_symmSubgroup 6
  have hwm : w ∈ symmSubgroup 7 := ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective wFn hwBij)
  have hwπ : LeftWeakLE w π := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hwm,
      inversionFinset_eq_filter_range hπ7]
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
    refine ⟨hij.1, hij.2.1, ?_⟩
    rw [longestPerm_apply_of_le (n := 6) (by omega), longestPerm_apply_of_le (n := 6) (by omega)]
    omega
  have hw : ∀ r : Fin 7, (pdPhiA_P.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiA r).val :=
    fun r ↦ by rw [pdPhiA_P_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hmemA : (P, p) ∈ partA 7 π w := by
    rw [mem_partA_iff_of_le hπdom hπ7 hwπ, hP_eq, hw_eq]
    refine ⟨mem_reducedPipeDreams_iff.mpr ⟨pdPhiA_P_isReduced, pdPhiA_P_wirePerm⟩,
      not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
    rw [southPipe_eq_list pdPhiA_P_list_spec hw, westPipe_eq_list pdPhiA_P_list_spec hw,
      (by decide : southPipeList 7 pdPhiA_P_list wFnPhiA 2 3 = 4),
      (by decide : westPipeList 7 pdPhiA_P_list wFnPhiA 2 3 = 6)]
    decide
  have hterm3 : phiTermIdx π .A 6 pdPhiA_P0 (1, 4) = 3 := by
    refine phiTermIdx_eq_three hπdom hπ7 pdPhiA_P0_isReduced
      (pdPhiA_P0_wirePerm ▸ hw_eq ▸ hwπ) pdPhiA_P0_aligned.1 ?_ ?_ ?_
    · rw [phiSeq_succ, phiSeq_zero, pdPhiA_steps_123.2.1]; exact pdPhiA_steps_123.1
    · rw [phiSeq_succ, phiSeq_succ, phiSeq_zero, pdPhiA_steps_123.2.1,
        pdPhiA_steps_123.2.2.1]
      exact pdPhiA_steps_123.2.2.2.1
    · rw [phiSeq_succ, phiSeq_succ, phiSeq_succ, phiSeq_zero, pdPhiA_steps_123.2.1,
        pdPhiA_steps_123.2.2.1, pdPhiA_steps_123.2.2.2.2.1]
      exact pdPhiA_steps_123.2.2.2.2.2.1
  have hend : phiEnd π .A 6 pdPhiA_P0 (1, 4) = (pdPhiA_P1, (0, 2)) := by
    rw [phiEnd_def, hterm3, phiSeq_succ, phiSeq_succ, phiSeq_succ, phiSeq_zero,
      pdPhiA_steps_123.2.1, pdPhiA_steps_123.2.2.1, pdPhiA_steps_123.2.2.2.2.1]
  have hphiA : phiA π pdPhiA_P (2, 3) = pdPhiA_Q := by
    have hwp23 : westPipe pdPhiA_P 2 3 = 6 :=
      (westPipe_eq_list pdPhiA_P_list_spec hw 2 3).trans (by decide)
    rw [phiA_def, hwp23, pdPhiA_swapP.1, pdPhiA_swapP.2, hend, phiZero_def,
      pdPhiA_steps_123.2.2.2.2.2.2]
  have hq_perm : pdPhiA_Q.wirePerm = swapPerm 2 3 * w := by
    have hread : pdPhiA_Q.readingWord = [2, 0, 4, 5, 3, 4, 5] := by decide
    have hwm_q : wordProd [2, 0, 4, 5, 3, 4, 5] ∈ symmSubgroup 7 :=
      wordProd_mem_symmSubgroup fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h
    rw [pdPhiA_Q.wirePerm_eq_wordProd_readingWord, hread]
    ext i
    by_cases hi : i < 7
    · rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm, hw_eq,
        permOf_apply wFnPhiA wFnPhiA_bij i hi]
      have hstep : ∀ x : Fin 7,
          (wordProd [2, 0, 4, 5, 3, 4, 5] : Equiv.Perm ℕ) x.val =
            (Equiv.swap 2 3) ((wFnPhiA x).val) := by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        intro x; revert x; dsimp only [wFnPhiA]; decide
      exact hstep ⟨i, hi⟩
    · rw [hwm_q i (not_lt.mp hi), Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        hwm i (not_lt.mp hi), coe_swapPerm, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hsig1 : sigmaRegion π .A 6 pdPhiA_P1 (0, 4) ⊂ sigmaRegion π .A 6 pdPhiA_P0 (1, 4) := by
    have hst := phiStep_props hπdom hπ7 pdPhiA_P0_isReduced
      (pdPhiA_P0_wirePerm ▸ hw_eq ▸ hwπ) pdPhiA_P0_aligned.1
    rw [pdPhiA_steps_123.2.1] at hst
    exact hst.2.2.2.2.1
  have hsig2 : sigmaRegion π .A 6 pdPhiA_P1 (0, 3) ⊂ sigmaRegion π .A 6 pdPhiA_P1 (0, 4) := by
    have hst := phiStep_props hπdom hπ7 pdPhiA_P1_isReduced
      (pdPhiA_P1_wirePerm ▸ hw_eq ▸ hwπ) pdPhiA_steps_123.1
    rw [pdPhiA_steps_123.2.2.1] at hst
    exact hst.2.2.2.2.1
  have hsig3 : sigmaRegion π .A 6 pdPhiA_P1 (0, 2) ⊂ sigmaRegion π .A 6 pdPhiA_P1 (0, 3) := by
    have hst := phiStep_props hπdom hπ7 pdPhiA_P1_isReduced
      (pdPhiA_P1_wirePerm ▸ hw_eq ▸ hwπ) pdPhiA_steps_123.2.2.2.1
    rw [pdPhiA_steps_123.2.2.2.2.1] at hst
    exact hst.2.2.2.2.1
  refine ⟨hmemA, ?_⟩
  rw [hP_eq, hP0_eq, hP1_eq, hQ_eq]
  exact ⟨pdPhiA_swapP.2, pdPhiA_swapP.1, pdPhiA_steps_123.2.1, pdPhiA_steps_123.2.2.1,
    pdPhiA_steps_123.2.2.2.2.1, hend, hphiA, hq_perm, hsig3, hsig2, hsig1⟩

end PhiAWitnesses

section PhiBWitnesses

private def wFnPhiB : Fin 7 → Fin 7 := ![1, 0, 5, 4, 6, 3, 2]
private def piFnPhiB : Fin 7 → Fin 7 := ![5, 4, 6, 2, 3, 1, 0]

private lemma wFnPhiB_bij : Function.Bijective wFnPhiB := by decide
private lemma piFnPhiB_bij : Function.Bijective piFnPhiB := by decide

private def pdPhiB_P0 : PipeDream 7 where
  crossings := {(0, 0), (0, 4), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
  mem_upper := by decide

private def pdPhiB_P0_list : List (ℕ × ℕ) :=
  [(0, 0), (0, 4), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)]

private lemma pdPhiB_P0_list_spec (r c : ℕ) :
    (r, c) ∈ pdPhiB_P0_list ↔ isCross pdPhiB_P0 (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdPhiB_P2 : PipeDream 7 where
  crossings := {(0, 0), (0, 4), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
  mem_upper := by decide

private def pdPhiB_P2_list : List (ℕ × ℕ) :=
  [(0, 0), (0, 4), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)]

private lemma pdPhiB_P2_list_spec (r c : ℕ) :
    (r, c) ∈ pdPhiB_P2_list ↔ isCross pdPhiB_P2 (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdPhiB_Q : PipeDream 7 where
  crossings :=
    {(0, 0), (0, 4), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
  mem_upper := by decide

private lemma pdPhiB_P0_wirePerm :
    pdPhiB_P0.wirePerm = ofPermFin 7 (Equiv.ofBijective wFnPhiB wFnPhiB_bij) := by
  refine wirePerm_of_reading (by decide : pdPhiB_P0.readingWord = [4, 0, 3, 2, 3, 4, 3, 5, 4])
    (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h)
    wFnPhiB_bij
    (fun x ↦ by
      simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
        Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
      revert x; dsimp only [wFnPhiB]; decide)

private lemma pdPhiB_P0_isReduced : pdPhiB_P0.IsReduced := by
  rw [pdPhiB_P0.isReduced_iff_card_eq_coxeterLength, pdPhiB_P0_wirePerm,
    coxeterLength_ofPermFin' wFnPhiB_bij]
  decide

private lemma pdPhiB_pi_props :
    let π := ofPermFin 7 (Equiv.ofBijective piFnPhiB piFnPhiB_bij)
    let w := ofPermFin 7 (Equiv.ofBijective wFnPhiB wFnPhiB_bij)
    IsDominant π ∧ π ∈ symmSubgroup 7 ∧ LeftWeakLE w π ∧
      lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6)) = 3 := by
  intro π w
  have hdom : IsDominant π := isDominant_of_fin piFnPhiB_bij (by dsimp only [piFnPhiB]; decide)
  have hpi7 : π ∈ symmSubgroup 7 :=
    ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective piFnPhiB piFnPhiB_bij)
  have hwpi : LeftWeakLE w π :=
    leftWeakLE_of_fin wFnPhiB_bij piFnPhiB_bij (by dsimp only [wFnPhiB, piFnPhiB]; decide)
  have hpi_inv : lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6)) = 3 := by
    have hw6 : (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6) = 4 :=
      permOf_inv_apply wFnPhiB_bij 6 4 (by decide)
    have hpi4 : (π : Equiv.Perm ℕ) 4 = 3 := by
      dsimp only [π]
      exact permOf_apply piFnPhiB piFnPhiB_bij 4 (by omega)
    rw [hw6, hpi4]
    have hlt_iff : ∀ i : ℕ, i < lehmerCode π⁻¹ 3 ↔ i < 3 := by
      intro i
      have h3 : (π : Equiv.Perm ℕ) 3 = 2 := by
        dsimp only [π]
        exact permOf_apply piFnPhiB piFnPhiB_bij 3 (by omega)
      have hiff : i < lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6)) ↔
          (i, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6) ∈ inversionFinset π :=
        (lt_lehmerCode_inv_tfae (w := w) hdom i 6).out 1 4
      rw [← hpi4, ← hw6, hiff]
      simp only [mem_inversionFinset_iff, hw6]
      constructor
      · intro ⟨hi4, hlt⟩
        have : i ≠ 3 := fun h ↦ by rw [h, h3, hpi4] at hlt; omega
        omega
      · intro hi3
        have hlt7 : ∀ a : Fin 7, a.val < 3 →
            piFnPhiB ⟨4, by decide⟩ < piFnPhiB a := by dsimp only [piFnPhiB]; decide
        refine ⟨by omega, ?_⟩
        dsimp only [π]
        rw [permOf_apply piFnPhiB piFnPhiB_bij i (by omega)]
        rw [show (π : Equiv.Perm ℕ) 4 = 3 from hpi4]
        exact hlt7 ⟨i, by omega⟩ hi3
    have hlt3 : ¬ 3 < lehmerCode π⁻¹ 3 := fun h ↦ by
      have := (hlt_iff 3).mp h; omega
    have hge3 : ¬ lehmerCode π⁻¹ 3 < 3 := fun h ↦ by
      have := (hlt_iff _).mpr h; omega
    omega
  exact ⟨hdom, hpi7, hwpi, hpi_inv⟩

private lemma isAligned_B_fin {D : PipeDream 7} {L : List (ℕ × ℕ)}
    (hcL : ∀ r c, (r, c) ∈ L ↔ isCross D (r, c))
    (hw : D.wirePerm = ofPermFin 7 (Equiv.ofBijective wFnPhiB wFnPhiB_bij))
    (hwf : ∀ r : Fin 7, (D.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiB r).val)
    {r c c0 a xa : ℕ} (hr : r < 7) (hc : c < 7) (hr3 : r < 3)
    (hbump : (⟨r, hr⟩, ⟨c, hc⟩) ∉ D.crossings)
    (hnw_le : c ≤ c0) (hnorth : northPipe D r c0 = 6)
    (hwa : westPipeList 7 L wFnPhiB r c = a)
    (ha6 : a < 6) (hxa : xa < 7)
    (hf_xa : wFnPhiB ⟨xa, hxa⟩ = ⟨a, by omega⟩)
    (hco : piFnPhiB ⟨xa, hxa⟩ < piFnPhiB ⟨4, by decide⟩) :
    IsAligned (ofPermFin 7 (Equiv.ofBijective piFnPhiB piFnPhiB_bij)) .B 6 D (r, c) := by
  refine (isAligned_def _ .B 6 D (r, c)).mpr ⟨not_isCross_fin hr hc hbump, ?_, ?_, ?_⟩
  · exact isNorthwestOfPipe_fin wFnPhiB_bij hw (k := 6) (yk := 4)
      (by decide) (by omega) hnw_le hnorth
  · rw [mem_coInversionSet_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      westPipe_eq_list hcL hwf, hwa]
    dsimp only
    simp only [Function.comp_apply]
    refine ⟨ha6, ?_⟩
    rw [hw, permOf_inv_apply' wFnPhiB_bij (by omega) hxa (congrArg Fin.val hf_xa),
      permOf_inv_apply' wFnPhiB_bij (by omega) (by decide : 4 < 7)
        (by dsimp only [wFnPhiB]; decide),
      permOf_apply piFnPhiB piFnPhiB_bij xa hxa,
      permOf_apply piFnPhiB piFnPhiB_bij 4 (by decide)]
    exact hco
  · rw [hw, pdPhiB_pi_props.2.2.2]; exact hr3

private lemma pdPhiB_steps_0123 :
    let π := ofPermFin 7 (Equiv.ofBijective piFnPhiB piFnPhiB_bij)
    let w := ofPermFin 7 (Equiv.ofBijective wFnPhiB wFnPhiB_bij)
    (pdPhiB_P0, (2, 3)) ∈ partB 7 π w ∧
    IsAligned π .B 6 pdPhiB_P0 (2, 3) ∧
    phiStep π .B 6 pdPhiB_P0 (2, 3) = (pdPhiB_P0, (2, 2)) ∧
    IsAligned π .B 6 pdPhiB_P0 (2, 2) ∧
    phiStep π .B 6 pdPhiB_P0 (2, 2) = (pdPhiB_P2, (1, 2)) ∧
    IsAligned π .B 6 pdPhiB_P2 (1, 2) ∧
    phiStep π .B 6 pdPhiB_P2 (1, 2) = (pdPhiB_P2, (1, 0)) ∧
    ¬ IsAligned π .B 6 pdPhiB_P2 (1, 0) ∧
    insertCross pdPhiB_P2 (1, 0) = pdPhiB_Q := by
  intro π w
  have hw0 : ∀ r : Fin 7, (pdPhiB_P0.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiB r).val :=
    fun r ↦ by rw [pdPhiB_P0_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hal0 : IsAligned π .B 6 pdPhiB_P0 (2, 3) :=
    isAligned_B_fin pdPhiB_P0_list_spec pdPhiB_P0_wirePerm hw0 (by omega) (by omega) (by omega)
      (by decide) (by omega) ((northPipe_eq_list pdPhiB_P0_list_spec hw0 2 4).trans (by decide))
      (a := 4) (xa := 3) (by decide) (by decide) (by omega) (by decide) (by decide)
  have hmemB : (pdPhiB_P0, (2, 3)) ∈ partB 7 π w := by
    rw [mem_partB_iff, mem_deltaPDPairs_iff_of_mem pdPhiB_pi_props.2.1]
    have hdom0 : IsDominatedPos pdPhiB_P0 π (2, 3) := by
      rw [isDominatedPos_def, pdPhiB_P0_wirePerm, southPipe_eq_list pdPhiB_P0_list_spec hw0,
        (by decide : southPipeList 7 pdPhiB_P0_list wFnPhiB 2 3 = 6),
        pdPhiB_pi_props.2.2.2]
      omega
    refine ⟨⟨mem_reducedPipeDreams_iff.mpr ⟨pdPhiB_P0_isReduced, pdPhiB_P0_wirePerm⟩,
      hdom0, not_isCross_fin (by omega) (by omega) (by decide)⟩, ?_⟩
    rw [mem_coInversionSet_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      westPipe_eq_list pdPhiB_P0_list_spec hw0, southPipe_eq_list pdPhiB_P0_list_spec hw0,
      (by decide : westPipeList 7 pdPhiB_P0_list wFnPhiB 2 3 = 4),
      (by decide : southPipeList 7 pdPhiB_P0_list wFnPhiB 2 3 = 6)]
    dsimp only [π, w]
    simp only [Function.comp_apply]
    refine ⟨by decide, ?_⟩
    rw [permOf_inv_apply' wFnPhiB_bij (by omega) (by omega : 3 < 7) (by decide),
      permOf_inv_apply' wFnPhiB_bij (by omega) (by omega : 4 < 7) (by decide),
      permOf_apply piFnPhiB piFnPhiB_bij 3 (by omega),
      permOf_apply piFnPhiB piFnPhiB_bij 4 (by omega)]
    decide
  have hsl0 : slidePos pdPhiB_P0 (2, 3) = (2, 2) :=
    slidePos_fin pdPhiB_P0_list_spec hw0 (a := 4)
      (isAligned_isSlidable pdPhiB_pi_props.1 hal0) (by decide) (by decide)
  have hnsw0 : ¬ IsAligned π .B 6 (swapPD pdPhiB_P0 (2, 2)) (swapTarget pdPhiB_P0 (2, 2)) := by
    have hsw0 : IsSwappable pdPhiB_P0 (2, 2) := by
      refine (isSwappable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
      rw [westPipe_eq_list pdPhiB_P0_list_spec hw0, southPipe_eq_list pdPhiB_P0_list_spec hw0,
        (by decide : westPipeList 7 pdPhiB_P0_list wFnPhiB 2 2 = 3),
        (by decide : southPipeList 7 pdPhiB_P0_list wFnPhiB 2 2 = 4)]
      exact mem_inversionFinset_inv_fin wFnPhiB_bij pdPhiB_P0_wirePerm
        (a := 3) (b := 4) (x := 5) (y := 3) (by decide) (by decide) (by decide) (by decide)
    have hst0 : swapTarget pdPhiB_P0 (2, 2) = (3, 0) :=
      swapTarget_fin pdPhiB_P0_isReduced pdPhiB_P0_list_spec hw0
        ((isCross_iff pdPhiB_P0 (3, 0)).mpr ⟨by omega, by omega, by decide⟩)
        (a := 3) (b := 4) (a' := 4) (b' := 3) (by decide) (by decide) (by decide) (by decide)
        (Or.inr ⟨rfl, rfl⟩)
    intro hal_sw
    have hcut := ((isAligned_def _ .B 6 _ _).mp hal_sw).2.2.2
    rw [hst0, (swapPD_spec pdPhiB_P0_isReduced hsw0).2.2.2.1, pdPhiB_P0_wirePerm,
      pdPhiB_pi_props.2.2.2] at hcut
    omega
  have hstep0 : phiStep π .B 6 pdPhiB_P0 (2, 3) = (pdPhiB_P0, (2, 2)) := by
    rw [phiStep_def, hsl0, ite_eq_right (fun h ↦ hnsw0 h.2)]
  have hal1 : IsAligned π .B 6 pdPhiB_P0 (2, 2) :=
    isAligned_B_fin pdPhiB_P0_list_spec pdPhiB_P0_wirePerm hw0 (by omega) (by omega) (by omega)
      (by decide) (by omega) ((northPipe_eq_list pdPhiB_P0_list_spec hw0 2 4).trans (by decide))
      (a := 3) (xa := 5) (by decide) (by decide) (by omega) (by decide) (by decide)
  have hsl1 : slidePos pdPhiB_P0 (2, 2) = (2, 0) :=
    slidePos_fin pdPhiB_P0_list_spec hw0 (a := 3)
      (isAligned_isSlidable pdPhiB_pi_props.1 hal1) (by decide) (by decide)
  have hsw1 : IsSwappable pdPhiB_P0 (2, 0) := by
    refine (isSwappable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
    rw [westPipe_eq_list pdPhiB_P0_list_spec hw0, southPipe_eq_list pdPhiB_P0_list_spec hw0,
      (by decide : westPipeList 7 pdPhiB_P0_list wFnPhiB 2 0 = 5),
      (by decide : southPipeList 7 pdPhiB_P0_list wFnPhiB 2 0 = 3)]
    exact mem_inversionFinset_inv_fin wFnPhiB_bij pdPhiB_P0_wirePerm
      (a := 3) (b := 5) (x := 5) (y := 2) (by decide) (by decide) (by decide) (by decide)
  have hst1 : swapTarget pdPhiB_P0 (2, 0) = (1, 2) :=
    swapTarget_fin pdPhiB_P0_isReduced pdPhiB_P0_list_spec hw0
      ((isCross_iff pdPhiB_P0 (1, 2)).mpr ⟨by omega, by omega, by decide⟩)
      (a := 5) (b := 3) (a' := 5) (b' := 3) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩)
  have hsp1 : swapPD pdPhiB_P0 (2, 0) = pdPhiB_P2 :=
    swapPD_eq_fin (p₀ := (2, 0)) (q₀ := (1, 2)) (not_isCross_fin (by omega) (by omega) (by decide))
      (by decide) hst1 (by decide) (by decide) (fun x ↦ by revert x; decide)
  have hP2_w : pdPhiB_P2.wirePerm = w := by
    rw [← hsp1, (swapPD_spec pdPhiB_P0_isReduced hsw1).2.2.2.1, pdPhiB_P0_wirePerm]
  have hw2 : ∀ r : Fin 7, (pdPhiB_P2.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiB r).val :=
    fun r ↦ by rw [hP2_w, permOf_apply _ _ r.val r.isLt]
  have hal2 : IsAligned π .B 6 pdPhiB_P2 (1, 2) :=
    isAligned_B_fin pdPhiB_P2_list_spec hP2_w hw2 (by omega) (by omega) (by omega) (by decide)
      (by omega) ((northPipe_eq_list pdPhiB_P2_list_spec hw2 1 5).trans (by decide))
      (a := 3) (xa := 5) (by decide) (by decide) (by omega) (by decide) (by decide)
  have hstep1 : phiStep π .B 6 pdPhiB_P0 (2, 2) = (pdPhiB_P2, (1, 2)) := by
    rw [phiStep_def, hsl1, ite_eq_left ⟨hsw1, by rw [hst1, hsp1]; exact hal2⟩, hst1, hsp1]
  have hsl2 : slidePos pdPhiB_P2 (1, 2) = (1, 0) :=
    slidePos_fin pdPhiB_P2_list_spec hw2 (a := 3)
      (isAligned_isSlidable pdPhiB_pi_props.1 hal2) (by decide) (by decide)
  have hnsw2 : ¬ IsSwappable pdPhiB_P2 (1, 0) := by
    intro hsw
    have hinv := ((isSwappable_def _ _).mp hsw).2
    rw [westPipe_eq_list pdPhiB_P2_list_spec hw2, southPipe_eq_list pdPhiB_P2_list_spec hw2,
      (by decide : westPipeList 7 pdPhiB_P2_list wFnPhiB 1 0 = 0),
      (by decide : southPipeList 7 pdPhiB_P2_list wFnPhiB 1 0 = 3)] at hinv
    exact not_mem_inversionFinset_inv_fin wFnPhiB_bij hP2_w
      (a := 0) (b := 3) (x := 1) (y := 5) (by decide) (by decide) (by omega) hinv
  have hstep2 : phiStep π .B 6 pdPhiB_P2 (1, 2) = (pdPhiB_P2, (1, 0)) := by
    rw [phiStep_def, hsl2, ite_eq_right (fun h ↦ hnsw2 h.1)]
  have hnal3 : ¬ IsAligned π .B 6 pdPhiB_P2 (1, 0) := by
    intro hal
    have hco := ((isAligned_def _ .B 6 _ _).mp hal).2.2.1
    rw [mem_coInversionSet_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      westPipe_eq_list pdPhiB_P2_list_spec hw2,
      (by decide : westPipeList 7 pdPhiB_P2_list wFnPhiB 1 0 = 0)] at hco
    have hc2 := hco.2
    dsimp only [π] at hc2
    rw [hP2_w] at hc2
    dsimp only [w] at hc2
    simp only [Function.comp_apply] at hc2
    rw [permOf_inv_apply' wFnPhiB_bij (by decide : 0 < 7) (by decide : 1 < 7)
        (by dsimp only [wFnPhiB]; decide),
      permOf_inv_apply' wFnPhiB_bij (by decide : 6 < 7) (by decide : 4 < 7)
        (by dsimp only [wFnPhiB]; decide),
      permOf_apply piFnPhiB piFnPhiB_bij 1 (by decide),
      permOf_apply piFnPhiB piFnPhiB_bij 4 (by decide)] at hc2
    exact absurd hc2 (by dsimp only [piFnPhiB]; decide)
  have hq_eq : insertCross pdPhiB_P2 (1, 0) = pdPhiB_Q := by
    ext x
    rw [insertCross_eq_toggleCross pdPhiB_P2
      (not_isCross_fin (by omega) (by omega) (by decide)) (by omega),
      crossings_toggleCross, ite_eq_right (by decide)]
    revert x; decide
  exact ⟨hmemB, hal0, hstep0, hal1, hstep1, hal2, hstep2, hnal3, hq_eq⟩

/-- Explicit witness for Figures `fig:Phi_B` (`4_delta_bijection.tex:292-422`) and `fig:Sigma_B`
(`4_delta_bijection.tex:701-836`): for `w = 2165743` (`[1, 0, 5, 4, 6, 3, 2]`),
`π = 6573421` (`[5, 4, 6, 2, 3, 1, 0]`), and `(P₀, (2, 3)) ∈ partB 7 π w`, `phiB π P₀ (2, 3) = Q`
along `(P₀, (2, 3)) → (P₀, (2, 2)) → (P₂, (1, 2)) → (P₂, (1, 0))` with
`Q.wirePerm = swapPerm 0 3 * w`, cutoff `lehmerCode π⁻¹ (π w⁻¹ 6) = 3`, and strict inclusions
`Σ_B(P₂, (1, 0)) ⊂ Σ_B(P₂, (1, 2)) ⊂ Σ_B(P₀, (2, 2)) ⊂ Σ_B(P₀, (2, 3))`. -/
theorem fig_PhiB_witness :
    let wFn : Fin 7 → Fin 7 := ![1, 0, 5, 4, 6, 3, 2]
    let πFn : Fin 7 → Fin 7 := ![5, 4, 6, 2, 3, 1, 0]
    have hwBij : Function.Bijective wFn := by decide
    have hπBij : Function.Bijective πFn := by decide
    let w := ofPermFin 7 (Equiv.ofBijective wFn hwBij)
    let π := ofPermFin 7 (Equiv.ofBijective πFn hπBij)
    let P₀ : PipeDream 7 := {
      crossings := {(0, 0), (0, 4), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
      mem_upper := by decide
    }
    let p₀ : ℕ × ℕ := (2, 3)
    let p₁ : ℕ × ℕ := (2, 2)
    let P₂ : PipeDream 7 := {
      crossings := {(0, 0), (0, 4), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
      mem_upper := by decide
    }
    let p₂ : ℕ × ℕ := (1, 2)
    let p₃ : ℕ × ℕ := (1, 0)
    let Q : PipeDream 7 := {
      crossings :=
        {(0, 0), (0, 4), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)}
      mem_upper := by decide
    }
    IsDominant π ∧ LeftWeakLE w π ∧ (P₀, p₀) ∈ partB 7 π w ∧
      lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6)) = 3 ∧
      phiStep π .B 6 P₀ p₀ = (P₀, p₁) ∧
      phiStep π .B 6 P₀ p₁ = (P₂, p₂) ∧
      phiStep π .B 6 P₂ p₂ = (P₂, p₃) ∧
      phiEnd π .B 6 P₀ p₀ = (P₂, p₃) ∧
      phiB π P₀ p₀ = Q ∧ Q.wirePerm = swapPerm 0 3 * w ∧
      sigmaRegion π .B 6 P₂ p₃ ⊂ sigmaRegion π .B 6 P₂ p₂ ∧
      sigmaRegion π .B 6 P₂ p₂ ⊂ sigmaRegion π .B 6 P₀ p₁ ∧
      sigmaRegion π .B 6 P₀ p₁ ⊂ sigmaRegion π .B 6 P₀ p₀ := by
  intro wFn πFn hwBij hπBij w π P₀ p₀ p₁ P₂ p₂ p₃ Q
  have hw_eq : w = ofPermFin 7 (Equiv.ofBijective wFnPhiB wFnPhiB_bij) := rfl
  have hP0_eq : P₀ = pdPhiB_P0 := rfl
  have hP2_eq : P₂ = pdPhiB_P2 := rfl
  have hQ_eq : Q = pdPhiB_Q := rfl
  have hπdom : IsDominant π := pdPhiB_pi_props.1
  have hπ7 : π ∈ symmSubgroup 7 := pdPhiB_pi_props.2.1
  have hwπ : LeftWeakLE w π := pdPhiB_pi_props.2.2.1
  have hcut : lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) 6)) = 3 :=
    pdPhiB_pi_props.2.2.2
  have hwm : w ∈ symmSubgroup 7 := ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective wFn hwBij)
  have hw0 : ∀ r : Fin 7, (P₀.wirePerm : Equiv.Perm ℕ) r.val = (wFnPhiB r).val :=
    fun r ↦ by rw [hP0_eq, pdPhiB_P0_wirePerm, permOf_apply _ _ r.val r.isLt]
  have hP0_red : P₀.IsReduced := hP0_eq ▸ pdPhiB_P0_isReduced
  have hP0_w : P₀.wirePerm = w := hP0_eq ▸ pdPhiB_P0_wirePerm.trans hw_eq.symm
  have hmemB : (P₀, p₀) ∈ partB 7 π w := pdPhiB_steps_0123.1
  have hal0 : IsAligned π .B 6 P₀ p₀ := pdPhiB_steps_0123.2.1
  have hst0 : phiStep π .B 6 P₀ p₀ = (P₀, p₁) := pdPhiB_steps_0123.2.2.1
  have hal1 : IsAligned π .B 6 P₀ p₁ := pdPhiB_steps_0123.2.2.2.1
  have hst1 : phiStep π .B 6 P₀ p₁ = (P₂, p₂) := pdPhiB_steps_0123.2.2.2.2.1
  have hal2 : IsAligned π .B 6 P₂ p₂ := pdPhiB_steps_0123.2.2.2.2.2.1
  have hst2 : phiStep π .B 6 P₂ p₂ = (P₂, p₃) := pdPhiB_steps_0123.2.2.2.2.2.2.1
  have hnal3 : ¬ IsAligned π .B 6 P₂ p₃ := pdPhiB_steps_0123.2.2.2.2.2.2.2.1
  have hq_ins : insertCross P₂ p₃ = Q := pdPhiB_steps_0123.2.2.2.2.2.2.2.2
  have hP2_red_w : P₂.IsReduced ∧ P₂.wirePerm = w := by
    have hst := phiStep_props hπdom hπ7 hP0_red (hP0_w ▸ hwπ) hal1
    rw [hst1] at hst
    exact ⟨hst.1, hst.2.1.trans hP0_w⟩
  have hterm3 : phiTermIdx π .B 6 P₀ p₀ = 3 := by
    refine phiTermIdx_eq_three hπdom hπ7 hP0_red (hP0_w ▸ hwπ) hal0 ?_ ?_ ?_
    · rw [phiSeq_succ, phiSeq_zero, hst0]; exact hal1
    · rw [phiSeq_succ, phiSeq_succ, phiSeq_zero, hst0, hst1]; exact hal2
    · rw [phiSeq_succ, phiSeq_succ, phiSeq_succ, phiSeq_zero, hst0, hst1, hst2]; exact hnal3
  have hend : phiEnd π .B 6 P₀ p₀ = (P₂, p₃) := by
    rw [phiEnd_def, hterm3, phiSeq_succ, phiSeq_succ, phiSeq_succ, phiSeq_zero, hst0, hst1, hst2]
  have hphiB : phiB π P₀ p₀ = Q := by
    have hsp0 : southPipe P₀ p₀.1 p₀.2 = 6 := by
      rw [hP0_eq]; exact (southPipe_eq_list pdPhiB_P0_list_spec hw0 2 3).trans (by decide)
    rw [phiB_def, hsp0, hend, phiZero_def, hq_ins]
  have hq_perm : Q.wirePerm = swapPerm 0 3 * w := by
    have hread : Q.readingWord = [4, 0, 2, 1, 3, 2, 4, 3, 5, 4] := by
      rw [hQ_eq]; decide
    have hwm_q : wordProd [4, 0, 2, 1, 3, 2, 4, 3, 5, 4] ∈ symmSubgroup 7 :=
      wordProd_mem_symmSubgroup fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h
    rw [Q.wirePerm_eq_wordProd_readingWord, hread]
    ext i
    by_cases hi : i < 7
    · rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm, hw_eq,
        permOf_apply wFnPhiB wFnPhiB_bij i hi]
      have hstep : ∀ x : Fin 7,
          (wordProd [4, 0, 2, 1, 3, 2, 4, 3, 5, 4] : Equiv.Perm ℕ) x.val =
            (Equiv.swap 0 3) ((wFnPhiB x).val) := by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        intro x; revert x; dsimp only [wFnPhiB]; decide
      exact hstep ⟨i, hi⟩
    · rw [hwm_q i (not_lt.mp hi), Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        hwm i (not_lt.mp hi), coe_swapPerm, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hsig1 : sigmaRegion π .B 6 P₀ p₁ ⊂ sigmaRegion π .B 6 P₀ p₀ := by
    have hst := phiStep_props hπdom hπ7 hP0_red (hP0_w ▸ hwπ) hal0
    rw [hst0] at hst
    exact hst.2.2.2.2.1
  have hsig2 : sigmaRegion π .B 6 P₂ p₂ ⊂ sigmaRegion π .B 6 P₀ p₁ := by
    have hst := phiStep_props hπdom hπ7 hP0_red (hP0_w ▸ hwπ) hal1
    rw [hst1] at hst
    exact hst.2.2.2.2.1
  have hsig3 : sigmaRegion π .B 6 P₂ p₃ ⊂ sigmaRegion π .B 6 P₂ p₂ := by
    have hst := phiStep_props hπdom hπ7 hP2_red_w.1 (hP2_red_w.2 ▸ hwπ) hal2
    rw [hst2] at hst
    exact hst.2.2.2.2.1
  exact ⟨hπdom, hwπ, hmemB, hcut, hst0, hst1, hst2, hend, hphiB, hq_perm, hsig3, hsig2, hsig1⟩

end PhiBWitnesses

section BackgroundWitnesses

private lemma reading_wordProd_fin {n : ℕ} {D : PipeDream n} {L : List ℕ}
    (hread : D.readingWord = L) (hL : ∀ r ∈ L, r + 1 < n) {f : Fin n → Fin n}
    (hf : Function.Bijective f)
    (hfin : ∀ x : Fin n, (wordProd L : Equiv.Perm ℕ) x.val = (f x).val) :
    D.wirePerm = ofPermFin n (Equiv.ofBijective f hf) :=
  wirePerm_of_reading hread hL hf hfin

/-- Witness for Figure `fig:pd examples` (`2_background.tex:66-107`): the first two pipe dreams
(`n = 5`) are reduced with permutations `31524` (`[2, 0, 4, 1, 3]`) and `15342`
(`[0, 4, 2, 3, 1]`), while the third pipe dream has 5 crossings and permutation `21534`
(`[1, 0, 4, 2, 3]`) of Coxeter length `3`, hence is not reduced. -/
theorem fig_pdExamples_witness :
    let w₁Fn : Fin 5 → Fin 5 := ![2, 0, 4, 1, 3]
    let w₂Fn : Fin 5 → Fin 5 := ![0, 4, 2, 3, 1]
    let w₃Fn : Fin 5 → Fin 5 := ![1, 0, 4, 2, 3]
    have hw₁Bij : Function.Bijective w₁Fn := by decide
    have hw₂Bij : Function.Bijective w₂Fn := by decide
    have hw₃Bij : Function.Bijective w₃Fn := by decide
    let D₁ : PipeDream 5 := {
      crossings := {(0, 0), (0, 1), (0, 3), (2, 0)}
      mem_upper := by decide
    }
    let D₂ : PipeDream 5 := {
      crossings := {(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}
      mem_upper := by decide
    }
    let D₃ : PipeDream 5 := {
      crossings := {(0, 0), (0, 2), (2, 0), (2, 1), (3, 0)}
      mem_upper := by decide
    }
    D₁.IsReduced ∧ D₁.wirePerm = ofPermFin 5 (Equiv.ofBijective w₁Fn hw₁Bij) ∧
      D₂.IsReduced ∧ D₂.wirePerm = ofPermFin 5 (Equiv.ofBijective w₂Fn hw₂Bij) ∧
      ¬ D₃.IsReduced ∧ D₃.wirePerm = ofPermFin 5 (Equiv.ofBijective w₃Fn hw₃Bij) := by
  intro w₁Fn w₂Fn w₃Fn hw₁Bij hw₂Bij hw₃Bij D₁ D₂ D₃
  have hw₁ : D₁.wirePerm = ofPermFin 5 (Equiv.ofBijective w₁Fn hw₁Bij) :=
    reading_wordProd_fin (by decide : D₁.readingWord = [3, 1, 0, 2])
      (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | h <;> first | omega | cases h) hw₁Bij
      (fun x ↦ by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        revert x; dsimp only [w₁Fn]; decide)
  have hw₂ : D₂.wirePerm = ofPermFin 5 (Equiv.ofBijective w₂Fn hw₂Bij) :=
    reading_wordProd_fin (by decide : D₂.readingWord = [1, 3, 2, 1, 3])
      (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h) hw₂Bij
      (fun x ↦ by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        revert x; dsimp only [w₂Fn]; decide)
  have hw₃ : D₃.wirePerm = ofPermFin 5 (Equiv.ofBijective w₃Fn hw₃Bij) :=
    reading_wordProd_fin (by decide : D₃.readingWord = [2, 0, 3, 2, 3])
      (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h) hw₃Bij
      (fun x ↦ by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        revert x; dsimp only [w₃Fn]; decide)
  have hr₁ : D₁.IsReduced := by
    rw [D₁.isReduced_iff_card_eq_coxeterLength, hw₁, coxeterLength_ofPermFin' hw₁Bij]
    have h1 : D₁.crossings.card = 4 := by decide
    have h2 : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        fun p ↦ p.1 < p.2 ∧ w₁Fn p.2 < w₁Fn p.1).card = 4 := by dsimp only [w₁Fn]; decide
    omega
  have hr₂ : D₂.IsReduced := by
    rw [D₂.isReduced_iff_card_eq_coxeterLength, hw₂, coxeterLength_ofPermFin' hw₂Bij]
    have h1 : D₂.crossings.card = 5 := by decide
    have h2 : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        fun p ↦ p.1 < p.2 ∧ w₂Fn p.2 < w₂Fn p.1).card = 5 := by dsimp only [w₂Fn]; decide
    omega
  have hr₃ : ¬ D₃.IsReduced := by
    intro hr
    rw [D₃.isReduced_iff_card_eq_coxeterLength, hw₃, coxeterLength_ofPermFin' hw₃Bij] at hr
    have h1 : D₃.crossings.card = 5 := by decide
    have h2 : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        fun p ↦ p.1 < p.2 ∧ w₃Fn p.2 < w₃Fn p.1).card = 3 := by dsimp only [w₃Fn]; decide
    omega
  exact ⟨hr₁, hw₁, hr₂, hw₂, hr₃, hw₃⟩

private def wFnSlideSwap : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]
private def wLitFnSlideSwap : Fin 6 → Fin 6 := ![1, 0, 4, 5, 3, 2]
private lemma wFnSlideSwap_bij : Function.Bijective wFnSlideSwap := by decide
private lemma wLitFnSlideSwap_bij : Function.Bijective wLitFnSlideSwap := by decide

private def pdSlideSwap_P : PipeDream 6 where
  crossings := {(0, 0), (0, 2), (0, 3), (1, 3), (2, 0), (2, 1), (3, 1)}
  mem_upper := by decide

private def pdSlideSwap_P_list : List (ℕ × ℕ) :=
  [(0, 0), (0, 2), (0, 3), (1, 3), (2, 0), (2, 1), (3, 1)]

private lemma pdSlideSwap_P_list_spec (r c : ℕ) :
    (r, c) ∈ pdSlideSwap_P_list ↔ isCross pdSlideSwap_P (r, c) :=
  isCross_iff_mem_list (by decide) (by decide) r c

private def pdSlideSwap_Q : PipeDream 6 where
  crossings := {(0, 0), (0, 2), (0, 3), (0, 4), (1, 3), (2, 1), (3, 1)}
  mem_upper := by decide

/-- Witness for Figure `fig:slide swap` (`2_background.tex:145-191`): for `w = 216543`
(`![1, 0, 5, 4, 3, 2]`), `P` with bump `p = (0, 4)` (`(1, 5)` 1-indexed) has `slidePos P p = (0, 1)`
(`(1, 2)` 1-indexed), `swapTarget P p = (2, 0)` (`(3, 1)` 1-indexed), and `swapPD P p = Q` reduced
with `Q.wirePerm = w`, whereas the literal third-panel TikZ diagram `QLit` (`2_background.tex:175`,
missing the crossing `(0, 4)`) has permutation `215643 ≠ 216543`. -/
theorem fig_slideSwap_witness :
    let wFn : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]
    let wLitFn : Fin 6 → Fin 6 := ![1, 0, 4, 5, 3, 2]
    have hwBij : Function.Bijective wFn := by decide
    have hwLitBij : Function.Bijective wLitFn := by decide
    let w := ofPermFin 6 (Equiv.ofBijective wFn hwBij)
    let wLit := ofPermFin 6 (Equiv.ofBijective wLitFn hwLitBij)
    let P : PipeDream 6 := {
      crossings := {(0, 0), (0, 2), (0, 3), (1, 3), (2, 0), (2, 1), (3, 1)}
      mem_upper := by decide
    }
    let p : ℕ × ℕ := (0, 4)
    let Q : PipeDream 6 := {
      crossings := {(0, 0), (0, 2), (0, 3), (0, 4), (1, 3), (2, 1), (3, 1)}
      mem_upper := by decide
    }
    let QLit : PipeDream 6 := {
      crossings := {(0, 0), (0, 2), (0, 3), (1, 3), (2, 1), (3, 1)}
      mem_upper := by decide
    }
    P.IsReduced ∧ P.wirePerm = w ∧ IsSlidable P p ∧ slidePos P p = (0, 1) ∧
      IsSwappable P p ∧ swapTarget P p = (2, 0) ∧ swapPD P p = Q ∧
      Q.IsReduced ∧ Q.wirePerm = w ∧ QLit.wirePerm = wLit ∧ QLit.wirePerm ≠ w := by
  intro wFn wLitFn hwBij hwLitBij w wLit P p Q QLit
  have hP_eq : P = pdSlideSwap_P := rfl
  have hQ_eq : Q = pdSlideSwap_Q := rfl
  have hw_eq : w = ofPermFin 6 (Equiv.ofBijective wFnSlideSwap wFnSlideSwap_bij) := rfl
  have hP_w : pdSlideSwap_P.wirePerm = ofPermFin 6
      (Equiv.ofBijective wFnSlideSwap wFnSlideSwap_bij) :=
    wirePerm_of_reading (by decide : pdSlideSwap_P.readingWord = [3, 2, 0, 4, 3, 2, 4])
      (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h)
      wFnSlideSwap_bij
      (fun x ↦ by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        revert x; dsimp only [wFnSlideSwap]; decide)
  have hP_red : pdSlideSwap_P.IsReduced := by
    rw [pdSlideSwap_P.isReduced_iff_card_eq_coxeterLength, hP_w,
      coxeterLength_ofPermFin' wFnSlideSwap_bij]
    decide
  have hwf : ∀ r : Fin 6, (pdSlideSwap_P.wirePerm : Equiv.Perm ℕ) r.val = (wFnSlideSwap r).val :=
    fun r ↦ by rw [hP_w, permOf_apply _ _ r.val r.isLt]
  have hsl : IsSlidable pdSlideSwap_P (0, 4) := by
    refine (isSlidable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
    rw [westPipe_eq_list pdSlideSwap_P_list_spec hwf,
      (by decide : westPipeList 6 pdSlideSwap_P_list wFnSlideSwap 0 4 = 4),
      hP_w, permOf_inv_apply' wFnSlideSwap_bij (by decide : 4 < 6) (by decide : 3 < 6)
        (by dsimp only [wFnSlideSwap]; decide)]
    decide
  have hsl_pos : slidePos pdSlideSwap_P (0, 4) = (0, 1) :=
    slidePos_fin pdSlideSwap_P_list_spec hwf (a := 4) hsl (by decide) (by decide)
  have hsw : IsSwappable pdSlideSwap_P (0, 4) := by
    refine (isSwappable_def _ _).mpr ⟨not_isCross_fin (by omega) (by omega) (by decide), ?_⟩
    rw [westPipe_eq_list pdSlideSwap_P_list_spec hwf,
      southPipe_eq_list pdSlideSwap_P_list_spec hwf,
      (by decide : westPipeList 6 pdSlideSwap_P_list wFnSlideSwap 0 4 = 4),
      (by decide : southPipeList 6 pdSlideSwap_P_list wFnSlideSwap 0 4 = 5)]
    exact mem_inversionFinset_inv_fin wFnSlideSwap_bij hP_w
      (a := 4) (b := 5) (x := 3) (y := 2) (by decide) (by decide) (by decide) (by decide)
  have hst : swapTarget pdSlideSwap_P (0, 4) = (2, 0) :=
    swapTarget_fin hP_red pdSlideSwap_P_list_spec hwf
      ((isCross_iff pdSlideSwap_P (2, 0)).mpr ⟨by omega, by omega, by decide⟩)
      (a := 4) (b := 5) (a' := 5) (b' := 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨rfl, rfl⟩)
  have hsp : swapPD pdSlideSwap_P (0, 4) = pdSlideSwap_Q :=
    swapPD_eq_fin (p₀ := (0, 4)) (q₀ := (2, 0))
      (not_isCross_fin (by omega) (by omega) (by decide)) (by decide) hst (by decide) (by decide)
      (fun x ↦ by revert x; decide)
  have hsp_spec := swapPD_spec hP_red hsw
  have hQLit_w : QLit.wirePerm = wLit :=
    reading_wordProd_fin (by decide : QLit.readingWord = [3, 2, 0, 4, 3, 4])
      (fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h) hwLitBij
      (fun x ↦ by
        simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, coe_simpleReflection]
        revert x; dsimp only [wLitFn]; decide)
  have hne : QLit.wirePerm ≠ w := by
    intro heq
    have h2 := congrArg (fun u : SymmInf ↦ (u : Equiv.Perm ℕ) 2) heq
    rw [hQLit_w, permOf_apply _ hwLitBij 2 (by decide), permOf_apply _ hwBij 2 (by decide)] at h2
    exact absurd h2 (by dsimp only [wLitFn, wFn]; decide)
  rw [hP_eq, hQ_eq, hw_eq]
  exact ⟨hP_red, hP_w, hsl, hsl_pos, hsw, hst, hsp,
    hsp ▸ hsp_spec.2.2.2.2.1, hsp ▸ hsp_spec.2.2.2.1.trans hP_w, hQLit_w, hne⟩

end BackgroundWitnesses

end Papers.arxiv_2508_11879
