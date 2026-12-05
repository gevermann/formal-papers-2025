module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03345.CirculantCert

/-!
# Weakly $H$-Closed Cases in Figure 4 of Lewis and Tefft

This module certifies all $36$ rows $(n, m)$ in Figure 4 (`\label{weaklyHclosed_cases}`, lines
542–602 of `main.tex`, `arXiv:2502.03345v1`). For each row
$(n, m)$ with tabulated minimal shift identity $D^\alpha(\mathbf{v}) = H^\beta(\mathbf{v})$ on
$K(\mathbb{Z}_m^n)$, the corresponding theorem establishes `IsWeaklyHClosed m n`,
`¬ IsHClosed m n`, `∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v`,
`MinimalWeakHClosedExp m n α`, and `MinimalHClosedExp m n α`.

Rows with $n \le 16$ are certified directly from `certify_weakly_hclosed_row_base` and
`certify_not_isHClosed`; the $n = 32$ rows ($3937 = 31 \cdot 127$ and
$751967 = 3937 \cdot 191$) are certified by Chinese remainder projection (`castTuple`) from the
$H$-closed prime factors $31, 127, 191$.

## Main declarations

- `Papers.arxiv_2502_03345.weakly_hclosed_row_4_21`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_4_847`:
  $n = 4$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_6_4`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_6_55`:
  $n = 6$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_8_4991`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_8_234577`:
  $n = 8$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_9_7`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_9_35`:
  $n = 9$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_10_2`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_10_26`:
  $n = 10$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_12_3`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_12_33`:
  $n = 12$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_16_1457`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_16_45167`:
  $n = 16$.
- `Papers.arxiv_2502_03345.weakly_hclosed_row_32_3937`,
  `Papers.arxiv_2502_03345.weakly_hclosed_row_32_751967`:
  $n = 32$.

## Source correspondence

- Section 4, Figure 4 (`\label{weaklyHclosed_cases}`, lines 542–602):
  `Papers.arxiv_2502_03345.weakly_hclosed_row_4_21`..
  `Papers.arxiv_2502_03345.weakly_hclosed_row_32_751967`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

private lemma certify_weakly_hclosed_row {m n : ℕ} [NeZero m] (L P : ℕ) {α : ℕ} {β : ℤ}
    (flα flP : List ℕ)
    (hw : checkWeaklyHClosedRow m n L α β flα = true)
    (hnh : checkNotIsHClosedRow m n L P flP = true) :
    IsWeaklyHClosed m n ∧ ¬ IsHClosed m n ∧
      (∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) ∧
      MinimalWeakHClosedExp m n α ∧ MinimalHClosedExp m n α := by
  obtain ⟨h1, h2, h3, h4⟩ := certify_weakly_hclosed_row_base L flα hw
  exact ⟨h1, (certify_not_isHClosed L P flP hnh).2, h2, h4, h3⟩

section TabulatedRows

/-- Row $(4, 21)$: weakly $H$-closed, not $H$-closed, minimal $D^{12} = H^2$. -/
theorem weakly_hclosed_row_4_21 :
    IsWeaklyHClosed 21 4 ∧ ¬ IsHClosed 21 4 ∧
      (∀ v ∈ cycleSubgroup 21 4, (map^[12]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 21 4 12 ∧ MinimalHClosedExp 21 4 12 :=
  certify_weakly_hclosed_row 1 24 [2, 2, 3] [2, 2, 2, 3] (by decide) (by decide)

/-- Row $(4, 77)$: weakly $H$-closed, not $H$-closed, minimal $D^{60} = H^2$. -/
theorem weakly_hclosed_row_4_77 :
    IsWeaklyHClosed 77 4 ∧ ¬ IsHClosed 77 4 ∧
      (∀ v ∈ cycleSubgroup 77 4, (map^[60]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 77 4 60 ∧ MinimalHClosedExp 77 4 60 :=
  certify_weakly_hclosed_row 1 120 [2, 2, 3, 5] [2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(4, 539)$: weakly $H$-closed, not $H$-closed, minimal $D^{420} = H^2$. -/
theorem weakly_hclosed_row_4_539 :
    IsWeaklyHClosed 539 4 ∧ ¬ IsHClosed 539 4 ∧
      (∀ v ∈ cycleSubgroup 539 4, (map^[420]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 539 4 420 ∧ MinimalHClosedExp 539 4 420 :=
  certify_weakly_hclosed_row 1 840 [2, 2, 3, 5, 7] [2, 2, 2, 3, 5, 7] (by decide) (by decide)

/-- Row $(4, 847)$: weakly $H$-closed, not $H$-closed, minimal $D^{660} = H^2$. -/
theorem weakly_hclosed_row_4_847 :
    IsWeaklyHClosed 847 4 ∧ ¬ IsHClosed 847 4 ∧
      (∀ v ∈ cycleSubgroup 847 4, (map^[660]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 847 4 660 ∧ MinimalHClosedExp 847 4 660 :=
  certify_weakly_hclosed_row 1 1320 [2, 2, 3, 5, 11] [2, 2, 2, 3, 5, 11] (by decide) (by decide)

/-- Row $(6, 4)$: weakly $H$-closed, not $H$-closed, minimal $D^4 = H^2$ on $K(\mathbb{Z}_4^6)$. -/
theorem weakly_hclosed_row_6_4 :
    IsWeaklyHClosed 4 6 ∧ ¬ IsHClosed 4 6 ∧
      (∀ v ∈ cycleSubgroup 4 6, (map^[4]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 4 6 4 ∧ MinimalHClosedExp 4 6 4 :=
  certify_weakly_hclosed_row 3 12 [2, 2] [2, 2, 3] (by decide) (by decide)

/-- Row $(6, 8)$: weakly $H$-closed, not $H$-closed, minimal $D^8 = H^{-2}$. -/
theorem weakly_hclosed_row_6_8 :
    IsWeaklyHClosed 8 6 ∧ ¬ IsHClosed 8 6 ∧
      (∀ v ∈ cycleSubgroup 8 6, (map^[8]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 8 6 8 ∧ MinimalHClosedExp 8 6 8 :=
  certify_weakly_hclosed_row 4 24 [2, 2, 2] [2, 2, 2, 3] (by decide) (by decide)

/-- Row $(6, 10)$: weakly $H$-closed, not $H$-closed, minimal $D^8 = H^{-2}$. -/
theorem weakly_hclosed_row_6_10 :
    IsWeaklyHClosed 10 6 ∧ ¬ IsHClosed 10 6 ∧
      (∀ v ∈ cycleSubgroup 10 6, (map^[8]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 10 6 8 ∧ MinimalHClosedExp 10 6 8 :=
  certify_weakly_hclosed_row 2 24 [2, 2, 2] [2, 2, 2, 3] (by decide) (by decide)

/-- Row $(6, 22)$: weakly $H$-closed, not $H$-closed, minimal $D^{20} = H^{-2}$. -/
theorem weakly_hclosed_row_6_22 :
    IsWeaklyHClosed 22 6 ∧ ¬ IsHClosed 22 6 ∧
      (∀ v ∈ cycleSubgroup 22 6, (map^[20]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 22 6 20 ∧ MinimalHClosedExp 22 6 20 :=
  certify_weakly_hclosed_row 2 60 [2, 2, 5] [2, 2, 3, 5] (by decide) (by decide)

/-- Row $(6, 34)$: weakly $H$-closed, not $H$-closed, minimal $D^{32} = H^{-2}$. -/
theorem weakly_hclosed_row_6_34 :
    IsWeaklyHClosed 34 6 ∧ ¬ IsHClosed 34 6 ∧
      (∀ v ∈ cycleSubgroup 34 6, (map^[32]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 34 6 32 ∧ MinimalHClosedExp 34 6 32 :=
  certify_weakly_hclosed_row 2 96 [2, 2, 2, 2, 2] [2, 2, 2, 2, 2, 3] (by decide) (by decide)

/-- Row $(6, 55)$: weakly $H$-closed, not $H$-closed, minimal $D^{40} = H^2$. -/
theorem weakly_hclosed_row_6_55 :
    IsWeaklyHClosed 55 6 ∧ ¬ IsHClosed 55 6 ∧
      (∀ v ∈ cycleSubgroup 55 6, (map^[40]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 55 6 40 ∧ MinimalHClosedExp 55 6 40 :=
  certify_weakly_hclosed_row 1 120 [2, 2, 2, 5] [2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(8, 4991)$: weakly $H$-closed, not $H$-closed, minimal $D^{660} = H^2$. -/
theorem weakly_hclosed_row_8_4991 :
    IsWeaklyHClosed 4991 8 ∧ ¬ IsHClosed 4991 8 ∧
      (∀ v ∈ cycleSubgroup 4991 8, (map^[660]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 4991 8 660 ∧ MinimalHClosedExp 4991 8 660 :=
  certify_weakly_hclosed_row 1 2640
    [2, 2, 3, 5, 11] [2, 2, 2, 2, 3, 5, 11] (by decide) (by decide)

/-- Row $(8, 9982)$: weakly $H$-closed, not $H$-closed, minimal $D^{660} = H^2$. -/
theorem weakly_hclosed_row_8_9982 :
    IsWeaklyHClosed 9982 8 ∧ ¬ IsHClosed 9982 8 ∧
      (∀ v ∈ cycleSubgroup 9982 8, (map^[660]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 9982 8 660 ∧ MinimalHClosedExp 9982 8 660 :=
  certify_weakly_hclosed_row 8 2640
    [2, 2, 3, 5, 11] [2, 2, 2, 2, 3, 5, 11] (by decide) (by decide)

/-- Row $(8, 234577)$: weakly $H$-closed, not $H$-closed, minimal $D^{15180} = H^{-2}$. -/
theorem weakly_hclosed_row_8_234577 :
    IsWeaklyHClosed 234577 8 ∧ ¬ IsHClosed 234577 8 ∧
      (∀ v ∈ cycleSubgroup 234577 8, (map^[15180]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 234577 8 15180 ∧ MinimalHClosedExp 234577 8 15180 :=
  certify_weakly_hclosed_row 1 60720
    [2, 2, 3, 5, 11, 23] [2, 2, 2, 2, 3, 5, 11, 23] (by decide) (by decide)

/-- Row $(9, 7)$: weakly $H$-closed, not $H$-closed, minimal $D^{114} = H^3$. -/
theorem weakly_hclosed_row_9_7 :
    IsWeaklyHClosed 7 9 ∧ ¬ IsHClosed 7 9 ∧
      (∀ v ∈ cycleSubgroup 7 9, (map^[114]) v = shiftZPow 3 v) ∧
      MinimalWeakHClosedExp 7 9 114 ∧ MinimalHClosedExp 7 9 114 :=
  certify_weakly_hclosed_row 0 342 [2, 3, 19] [2, 3, 3, 19] (by decide) (by decide)

/-- Row $(9, 13)$: weakly $H$-closed, not $H$-closed, minimal $D^{732} = H^{-3}$. -/
theorem weakly_hclosed_row_9_13 :
    IsWeaklyHClosed 13 9 ∧ ¬ IsHClosed 13 9 ∧
      (∀ v ∈ cycleSubgroup 13 9, (map^[732]) v = shiftZPow (-3) v) ∧
      MinimalWeakHClosedExp 13 9 732 ∧ MinimalHClosedExp 13 9 732 :=
  certify_weakly_hclosed_row 0 2196 [2, 2, 3, 61] [2, 2, 3, 3, 61] (by decide) (by decide)

/-- Row $(9, 14)$: weakly $H$-closed, not $H$-closed, minimal $D^{798} = H^3$. -/
theorem weakly_hclosed_row_9_14 :
    IsWeaklyHClosed 14 9 ∧ ¬ IsHClosed 14 9 ∧
      (∀ v ∈ cycleSubgroup 14 9, (map^[798]) v = shiftZPow 3 v) ∧
      MinimalWeakHClosedExp 14 9 798 ∧ MinimalHClosedExp 14 9 798 :=
  certify_weakly_hclosed_row 1 2394 [2, 3, 7, 19] [2, 3, 3, 7, 19] (by decide) (by decide)

/-- Row $(9, 35)$: weakly $H$-closed, not $H$-closed, minimal $D^{7068} = H^{-3}$. -/
theorem weakly_hclosed_row_9_35 :
    IsWeaklyHClosed 35 9 ∧ ¬ IsHClosed 35 9 ∧
      (∀ v ∈ cycleSubgroup 35 9, (map^[7068]) v = shiftZPow (-3) v) ∧
      MinimalWeakHClosedExp 35 9 7068 ∧ MinimalHClosedExp 35 9 7068 :=
  certify_weakly_hclosed_row 0 21204
    [2, 2, 3, 19, 31] [2, 2, 3, 3, 19, 31] (by decide) (by decide)

/-- Row $(10, 2)$: weakly $H$-closed, not $H$-closed, minimal $D^6 = H^{-2}$. -/
theorem weakly_hclosed_row_10_2 :
    IsWeaklyHClosed 2 10 ∧ ¬ IsHClosed 2 10 ∧
      (∀ v ∈ cycleSubgroup 2 10, (map^[6]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 2 10 6 ∧ MinimalHClosedExp 2 10 6 :=
  certify_weakly_hclosed_row 2 30 [2, 3] [2, 3, 5] (by decide) (by decide)

/-- Row $(10, 4)$: weakly $H$-closed, not $H$-closed, minimal $D^{12} = H^{-4}$. -/
theorem weakly_hclosed_row_10_4 :
    IsWeaklyHClosed 4 10 ∧ ¬ IsHClosed 4 10 ∧
      (∀ v ∈ cycleSubgroup 4 10, (map^[12]) v = shiftZPow (-4) v) ∧
      MinimalWeakHClosedExp 4 10 12 ∧ MinimalHClosedExp 4 10 12 :=
  certify_weakly_hclosed_row 3 60 [2, 2, 3] [2, 2, 3, 5] (by decide) (by decide)

/-- Row $(10, 6)$: weakly $H$-closed, not $H$-closed, minimal $D^{48} = H^4$. -/
theorem weakly_hclosed_row_10_6 :
    IsWeaklyHClosed 6 10 ∧ ¬ IsHClosed 6 10 ∧
      (∀ v ∈ cycleSubgroup 6 10, (map^[48]) v = shiftZPow 4 v) ∧
      MinimalWeakHClosedExp 6 10 48 ∧ MinimalHClosedExp 6 10 48 :=
  certify_weakly_hclosed_row 2 240 [2, 2, 2, 2, 3] [2, 2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(10, 8)$: weakly $H$-closed, not $H$-closed, minimal $D^{24} = H^2$. -/
theorem weakly_hclosed_row_10_8 :
    IsWeaklyHClosed 8 10 ∧ ¬ IsHClosed 8 10 ∧
      (∀ v ∈ cycleSubgroup 8 10, (map^[24]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 8 10 24 ∧ MinimalHClosedExp 8 10 24 :=
  certify_weakly_hclosed_row 4 120 [2, 2, 2, 3] [2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(10, 12)$: weakly $H$-closed, not $H$-closed, minimal $D^{48} = H^4$. -/
theorem weakly_hclosed_row_10_12 :
    IsWeaklyHClosed 12 10 ∧ ¬ IsHClosed 12 10 ∧
      (∀ v ∈ cycleSubgroup 12 10, (map^[48]) v = shiftZPow 4 v) ∧
      MinimalWeakHClosedExp 12 10 48 ∧ MinimalHClosedExp 12 10 48 :=
  certify_weakly_hclosed_row 3 240 [2, 2, 2, 2, 3] [2, 2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(10, 21)$: weakly $H$-closed, not $H$-closed, minimal $D^{96} = H^{-2}$. -/
theorem weakly_hclosed_row_10_21 :
    IsWeaklyHClosed 21 10 ∧ ¬ IsHClosed 21 10 ∧
      (∀ v ∈ cycleSubgroup 21 10, (map^[96]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 21 10 96 ∧ MinimalHClosedExp 21 10 96 :=
  certify_weakly_hclosed_row 1 480
    [2, 2, 2, 2, 2, 3] [2, 2, 2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(10, 26)$: weakly $H$-closed, not $H$-closed, minimal $D^{336} = H^{-2}$. -/
theorem weakly_hclosed_row_10_26 :
    IsWeaklyHClosed 26 10 ∧ ¬ IsHClosed 26 10 ∧
      (∀ v ∈ cycleSubgroup 26 10, (map^[336]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 26 10 336 ∧ MinimalHClosedExp 26 10 336 :=
  certify_weakly_hclosed_row 2 1680
    [2, 2, 2, 2, 3, 7] [2, 2, 2, 2, 3, 5, 7] (by decide) (by decide)

/-- Row $(12, 3)$: weakly $H$-closed, not $H$-closed, minimal $D^6 = H^{-3}$. -/
theorem weakly_hclosed_row_12_3 :
    IsWeaklyHClosed 3 12 ∧ ¬ IsHClosed 3 12 ∧
      (∀ v ∈ cycleSubgroup 3 12, (map^[6]) v = shiftZPow (-3) v) ∧
      MinimalWeakHClosedExp 3 12 6 ∧ MinimalHClosedExp 3 12 6 :=
  certify_weakly_hclosed_row 3 24 [2, 3] [2, 2, 2, 3] (by decide) (by decide)

/-- Row $(12, 4)$: weakly $H$-closed, not $H$-closed, minimal $D^8 = H^4$. -/
theorem weakly_hclosed_row_12_4 :
    IsWeaklyHClosed 4 12 ∧ ¬ IsHClosed 4 12 ∧
      (∀ v ∈ cycleSubgroup 4 12, (map^[8]) v = shiftZPow 4 v) ∧
      MinimalWeakHClosedExp 4 12 8 ∧ MinimalHClosedExp 4 12 8 :=
  certify_weakly_hclosed_row 6 24 [2, 2, 2] [2, 2, 2, 3] (by decide) (by decide)

/-- Row $(12, 8)$: weakly $H$-closed, not $H$-closed, minimal $D^{16} = H^{-4}$. -/
theorem weakly_hclosed_row_12_8 :
    IsWeaklyHClosed 8 12 ∧ ¬ IsHClosed 8 12 ∧
      (∀ v ∈ cycleSubgroup 8 12, (map^[16]) v = shiftZPow (-4) v) ∧
      MinimalWeakHClosedExp 8 12 16 ∧ MinimalHClosedExp 8 12 16 :=
  certify_weakly_hclosed_row 8 48 [2, 2, 2, 2] [2, 2, 2, 2, 3] (by decide) (by decide)

/-- Row $(12, 9)$: weakly $H$-closed, not $H$-closed, minimal $D^{18} = H^3$. -/
theorem weakly_hclosed_row_12_9 :
    IsWeaklyHClosed 9 12 ∧ ¬ IsHClosed 9 12 ∧
      (∀ v ∈ cycleSubgroup 9 12, (map^[18]) v = shiftZPow 3 v) ∧
      MinimalWeakHClosedExp 9 12 18 ∧ MinimalHClosedExp 9 12 18 :=
  certify_weakly_hclosed_row 5 72 [2, 3, 3] [2, 2, 2, 3, 3] (by decide) (by decide)

/-- Row $(12, 16)$: weakly $H$-closed, not $H$-closed, minimal $D^{32} = H^4$. -/
theorem weakly_hclosed_row_12_16 :
    IsWeaklyHClosed 16 12 ∧ ¬ IsHClosed 16 12 ∧
      (∀ v ∈ cycleSubgroup 16 12, (map^[32]) v = shiftZPow 4 v) ∧
      MinimalWeakHClosedExp 16 12 32 ∧ MinimalHClosedExp 16 12 32 :=
  certify_weakly_hclosed_row 10 96 [2, 2, 2, 2, 2] [2, 2, 2, 2, 2, 3] (by decide) (by decide)

/-- Row $(12, 27)$: weakly $H$-closed, not $H$-closed, minimal $D^{54} = H^{-3}$. -/
theorem weakly_hclosed_row_12_27 :
    IsWeaklyHClosed 27 12 ∧ ¬ IsHClosed 27 12 ∧
      (∀ v ∈ cycleSubgroup 27 12, (map^[54]) v = shiftZPow (-3) v) ∧
      MinimalWeakHClosedExp 27 12 54 ∧ MinimalHClosedExp 27 12 54 :=
  certify_weakly_hclosed_row 7 216 [2, 3, 3, 3] [2, 2, 2, 3, 3, 3] (by decide) (by decide)

/-- Row $(12, 33)$: weakly $H$-closed, not $H$-closed, minimal $D^{30} = H^{-3}$. -/
theorem weakly_hclosed_row_12_33 :
    IsWeaklyHClosed 33 12 ∧ ¬ IsHClosed 33 12 ∧
      (∀ v ∈ cycleSubgroup 33 12, (map^[30]) v = shiftZPow (-3) v) ∧
      MinimalWeakHClosedExp 33 12 30 ∧ MinimalHClosedExp 33 12 30 :=
  certify_weakly_hclosed_row 3 120 [2, 3, 5] [2, 2, 2, 3, 5] (by decide) (by decide)

/-- Row $(16, 1457)$: weakly $H$-closed, not $H$-closed, minimal $D^{1380} = H^2$. -/
theorem weakly_hclosed_row_16_1457 :
    IsWeaklyHClosed 1457 16 ∧ ¬ IsHClosed 1457 16 ∧
      (∀ v ∈ cycleSubgroup 1457 16, (map^[1380]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 1457 16 1380 ∧ MinimalHClosedExp 1457 16 1380 :=
  certify_weakly_hclosed_row 1 11040
    [2, 2, 3, 5, 23] [2, 2, 2, 2, 2, 3, 5, 23] (by decide) (by decide)

/-- Row $(16, 2914)$: weakly $H$-closed, not $H$-closed, minimal $D^{1380} = H^2$. -/
theorem weakly_hclosed_row_16_2914 :
    IsWeaklyHClosed 2914 16 ∧ ¬ IsHClosed 2914 16 ∧
      (∀ v ∈ cycleSubgroup 2914 16, (map^[1380]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 2914 16 1380 ∧ MinimalHClosedExp 2914 16 1380 :=
  certify_weakly_hclosed_row 16 11040
    [2, 2, 3, 5, 23] [2, 2, 2, 2, 2, 3, 5, 23] (by decide) (by decide)

/-- Row $(16, 45167)$: weakly $H$-closed, not $H$-closed, minimal $D^{42780} = H^{-2}$. -/
theorem weakly_hclosed_row_16_45167 :
    IsWeaklyHClosed 45167 16 ∧ ¬ IsHClosed 45167 16 ∧
      (∀ v ∈ cycleSubgroup 45167 16, (map^[42780]) v = shiftZPow (-2) v) ∧
      MinimalWeakHClosedExp 45167 16 42780 ∧ MinimalHClosedExp 45167 16 42780 :=
  certify_weakly_hclosed_row 1 342240
    [2, 2, 3, 5, 23, 31] [2, 2, 2, 2, 2, 3, 5, 23, 31] (by decide) (by decide)

end TabulatedRows

section Length32

private lemma castTuple_mem_cycleSubgroup {m₁ m n : ℕ} [NeZero m₁] [NeZero m]
    (hdvd : m₁ ∣ m) {v : Fin n → ZMod m} (hv : v ∈ cycleSubgroup m n) :
    castTuple hdvd v ∈ cycleSubgroup m₁ n := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq] at hv ⊢
  rcases hv with ⟨β, hβ, h⟩
  exact ⟨β, hβ, by rw [map_iterate_castTuple, h]⟩

private lemma eq_of_castTuple_eq {m₁ m₂ n : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) {u w : Fin n → ZMod (m₁ * m₂)}
    (h1 : castTuple (dvd_mul_right m₁ m₂) u = castTuple (dvd_mul_right m₁ m₂) w)
    (h2 : castTuple (dvd_mul_left m₂ m₁) u = castTuple (dvd_mul_left m₂ m₁) w) :
    u = w := by
  have hne : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
  ext i
  let d : ZMod (m₁ * m₂) := u i - w i
  have hd_eq : ((d.val : ℕ) : ZMod (m₁ * m₂)) = d := ZMod.natCast_zmod_val d
  have hdvd_cast : ∀ {p : ℕ} (hd : p ∣ m₁ * m₂),
      castTuple hd u = castTuple hd w → p ∣ d.val := by
    intro p hd hcast
    have hz : ZMod.castHom hd (ZMod p) d = 0 := by
      change ZMod.castHom hd (ZMod p) (u i - w i) = 0
      rw [_root_.map_sub, ← castTuple_apply, ← castTuple_apply, hcast, sub_self]
    rw [← hd_eq, map_natCast] at hz
    exact (ZMod.natCast_eq_zero_iff d.val p).mp hz
  have hdvd : m₁ * m₂ ∣ d.val := hcop.mul_dvd_of_dvd_of_dvd (hdvd_cast _ h1) (hdvd_cast _ h2)
  have hd0 : d = 0 := by
    rw [← hd_eq, Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt d), Nat.cast_zero]
  exact sub_eq_zero.mp hd0

private lemma forall_cycleSubgroup_map_iterate_mul {m m₁ m₂ n α : ℕ} [NeZero m] [NeZero m₁]
    [NeZero m₂] (hm : m = m₁ * m₂) (hcop : Nat.Coprime m₁ m₂) {β : ℤ}
    (h1 : ∀ v ∈ cycleSubgroup m₁ n, (map^[α]) v = shiftZPow β v)
    (h2 : ∀ v ∈ cycleSubgroup m₂ n, (map^[α]) v = shiftZPow β v) :
    ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v := by
  subst hm
  intro v hv
  apply eq_of_castTuple_eq hcop
  · rw [← map_iterate_castTuple, ← shiftZPow_castTuple]
    exact h1 _ (castTuple_mem_cycleSubgroup (dvd_mul_right m₁ m₂) hv)
  · rw [← map_iterate_castTuple, ← shiftZPow_castTuple]
    exact h2 _ (castTuple_mem_cycleSubgroup (dvd_mul_left m₂ m₁) hv)

private lemma forall_cycleSubgroup_map_iterate_mul_exp {m n α : ℕ} [NeZero m] {β : ℤ}
    (h : ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) (k : ℕ) :
    ∀ v ∈ cycleSubgroup m n, (map^[k * α]) v = shiftZPow ((k : ℤ) * β) v := by
  induction k with
  | zero =>
    intro v _
    simp only [zero_mul, Function.iterate_zero_apply, Nat.cast_zero, shiftZPow_zero]
  | succ k ih =>
    intro v hv
    rw [Nat.add_one_mul, add_comm (k * α) α, Function.iterate_add_apply, ih v hv,
      map_iterate_shiftZPow, h v hv, ← shiftZPow_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma forall_cycleSubgroup_map_iterate_of_mul {m n α₀ : ℕ} [NeZero m] {β₀ β : ℤ}
    (h : ∀ v ∈ cycleSubgroup m n, (map^[α₀]) v = shiftZPow β₀ v) (k : ℕ)
    (hmod : (k : ℤ) * β₀ ≡ β [ZMOD n]) :
    ∀ v ∈ cycleSubgroup m n, (map^[k * α₀]) v = shiftZPow β v :=
  fun v hv ↦ by rw [forall_cycleSubgroup_map_iterate_mul_exp h k v hv, shiftZPow_eq_of_modEq hmod v]

private lemma forall_cycleSubgroup_dvd {m₁ m n r : ℕ} [NeZero m₁] [NeZero m]
    (hdvd : m₁ ∣ m) {γ : ℤ}
    (h : ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v) :
    ∀ v ∈ cycleSubgroup m₁ n, (map^[r]) v = shiftZPow γ v := by
  let v₀ : Fin n → ZMod m := (map^[maxLen m n]) (basicTuple m n)
  have hv₀_eq := congrArg (castTuple hdvd) (h v₀ (map_iterate_maxLen_mem_cycleSubgroup _))
  rw [← map_iterate_castTuple, ← shiftZPow_castTuple, ← map_iterate_castTuple,
    castTuple_basicTuple, ← Function.iterate_add_apply, add_comm r (maxLen m n)] at hv₀_eq
  exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple hv₀_eq

private lemma shiftZPow_eq_mod_fin_local {n : ℕ} {R : Type*} [NeZero n] (β : ℤ) (v : Fin n → R) :
    ∃ b : Fin n, shiftZPow β v = shiftZPow (b.val : ℤ) v := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  refine ⟨⟨(β % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg β hn.ne'; have h2 := Int.emod_lt_of_pos β hn; omega⟩, ?_⟩
  have hb : (((β % (n : ℤ)).toNat : ℕ) : ℤ) = β % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg β hn.ne')
  exact shiftZPow_eq_of_modEq (by rw [hb]; exact (Int.mod_modEq β n).symm) v

private lemma dvd_of_minimalHClosedExp {m n α₀ : ℕ} [NeZero m] (hn : 2 ≤ n) {β₀ : ℤ}
    (hlo : -(n : ℤ) < β₀) (hhi : β₀ < n) (hne : β₀ ≠ 0)
    (hstep : ∀ v ∈ cycleSubgroup m n, (map^[α₀]) v = shiftZPow β₀ v)
    (hmin : MinimalHClosedExp m n α₀) {r : ℕ} {γ : ℤ}
    (hr : ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v) :
    α₀ ∣ r := by
  have hn_nz : NeZero n := ⟨by omega⟩
  rw [minimalHClosedExp_def] at hmin
  let v₀ : Fin n → ZMod m := (map^[maxLen m n]) (basicTuple m n)
  have hv₀_mem : v₀ ∈ cycleSubgroup m n := map_iterate_maxLen_mem_cycleSubgroup (basicTuple m n)
  obtain ⟨bα, hbα⟩ := shiftZPow_eq_mod_fin_local β₀ v₀
  have hα_hit : (map^[α₀]) v₀ = shiftZPow (bα.val : ℤ) v₀ := (hstep v₀ hv₀_mem).trans hbα
  have hα_min :
      ∀ t, 0 < t → t < α₀ → ¬ ∃ b : Fin n, (map^[t]) v₀ = shiftZPow (b.val : ℤ) v₀ := by
    rintro t ht_pos ht_lt ⟨b, hb⟩
    have hcyc_t : ∀ v ∈ cycleSubgroup m n, (map^[t]) v = shiftZPow (b.val : ℤ) v := by
      rw [← Function.iterate_add_apply, add_comm t (maxLen m n)] at hb
      exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple hb
    by_cases hb0 : b = 0
    · subst hb0; simp only [Fin.val_zero, CharP.cast_eq_zero, shiftZPow_zero] at hcyc_t
      apply hmin.2 (α₀ - t) (by omega) (by omega) β₀ hlo hhi hne
      intro v hv
      have hadd : (map^[α₀ - t]) ((map^[t]) v) = (map^[α₀]) v := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht_lt.le]
      rw [hcyc_t v hv] at hadd; exact hadd.trans (hstep v hv)
    · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h0 ↦ hb0 (Fin.ext h0)
      exact hmin.2 t ht_pos ht_lt (b.val : ℤ) (by omega) (by omega) (by omega) hcyc_t
  exact dvd_of_minimal_shift_exp hmin.1 ⟨bα, hα_hit⟩ hα_min (hr v₀ hv₀_mem)

private lemma isWeaklyHClosed_of_cycleSubgroup {m n α : ℕ} [NeZero m] (hα : 0 < α) {β : ℤ}
    (hlo : -(n : ℤ) < β) (hhi : β < n) (hne : β ≠ 0)
    (hstep : ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) :
    IsWeaklyHClosed m n := by
  rw [isWeaklyHClosed_iff_isWeaklyHClosedSeq_basicTuple,
    isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow]
  exact ⟨α, hα, β, hlo, hhi, hne,
    fun v hv ↦ hstep v ((mem_cycleAddSubgroup_iff v).mpr ⟨basicTuple m n, hv⟩)⟩

private lemma minimalWeakHClosedExp_of_minimalHClosedExp {m n α : ℕ} [NeZero m]
    (h : MinimalHClosedExp m n α) : MinimalWeakHClosedExp m n α := by
  rw [minimalHClosedExp_def] at h; rw [minimalWeakHClosedExp_def]
  exact ⟨h.1, fun r hr1 hr2 γ hlo hhi _ h0 _ ↦ h.2 r hr1 hr2 γ hlo hhi h0⟩

private lemma modEq_of_shiftZPow_cycle_eq (m n L α₀ : ℕ) [NeZero m] [NeZero n] {β₀ γ δ : ℤ}
    (hα₀ : 0 < α₀)
    (hbt : List.ofFn (fastCoeffMod m n (L + α₀)) =
      List.ofFn (shiftCoeffMod m n β₀ (fastCoeffMod m n L)))
    (hnofix : (List.range' 1 (n - 1)).all (fun c ↦
      decide (List.ofFn (fastCoeffMod m n L) ≠
        List.ofFn (shiftCoeffMod m n (c : ℤ) (fastCoeffMod m n L)))) = true)
    (hγ : ∀ v ∈ cycleSubgroup m n, shiftZPow γ v = shiftZPow δ v) :
    γ ≡ δ [ZMOD n] := by
  let v₀ : Fin n → ZMod m := (map^[L]) (basicTuple m n)
  have hv₀_step : (map^[α₀]) v₀ = shiftZPow β₀ v₀ := by
    have hbt' := (shiftCoeffMod_fastCoeffMod_eq m L α₀ β₀).mpr (List.ofFn_inj.mp hbt)
    simpa only [v₀, ← Function.iterate_add_apply, add_comm α₀ L] using hbt'
  have hmul : ∀ k : ℕ, (map^[k * α₀]) v₀ = shiftZPow ((k : ℤ) * β₀) v₀ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_one_mul, add_comm (k * α₀) α₀, Function.iterate_add_apply, ih,
        map_iterate_shiftZPow, hv₀_step, ← shiftZPow_add, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
  have hper_L : (map^[L + n * α₀]) (basicTuple m n) = (map^[L]) (basicTuple m n) := by
    rw [add_comm L (n * α₀), Function.iterate_add_apply]; change (map^[n * α₀]) v₀ = v₀
    rw [hmul n]
    simpa only [zero_add, mul_comm (n : ℤ) β₀] using
      (shiftZPow_add_mul_n (0 : ℤ) β₀ v₀).trans (shiftZPow_zero v₀)
  have hlen : len (basicTuple m n) ≤ L :=
    len_le_of_iterate_eq (Nat.mul_pos (NeZero.pos n) hα₀) hper_L
  have hv₀_mem : v₀ ∈ cycleSubgroup m n :=
    (mem_cycleAddSubgroup_iff v₀).mpr
      ⟨basicTuple m n, (mem_cycle_iff_exists_ge_len _ _).mpr ⟨L, hlen, rfl⟩⟩
  have hfix : shiftZPow (γ - δ) v₀ = v₀ := by
    have heq := congrArg (shiftZPow (-δ)) (hγ v₀ hv₀_mem)
    rwa [← shiftZPow_add, ← shiftZPow_add, neg_add_cancel, shiftZPow_zero, neg_add_eq_sub] at heq
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  let c : ℕ := ((γ - δ) % (n : ℤ)).toNat
  have hc_int : (c : ℤ) = (γ - δ) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn_pos.ne')
  have hmod_c : (c : ℤ) ≡ γ - δ [ZMOD n] := by rw [hc_int]; exact Int.mod_modEq (γ - δ) n
  have hfix_c :
      (map^[L + 0]) (basicTuple m n) = shiftZPow (c : ℤ) ((map^[L]) (basicTuple m n)) := by
    rw [add_zero]; exact hfix.symm.trans (shiftZPow_eq_of_modEq hmod_c.symm v₀)
  have hfix_f := (shiftCoeffMod_fastCoeffMod_eq m L 0 (c : ℤ)).mp hfix_c
  rw [add_zero] at hfix_f
  by_contra hndvd
  have hnd0 : c ≠ 0 := by
    intro h0; apply hndvd; rw [Int.modEq_iff_dvd, ← neg_sub γ δ, dvd_neg]
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hclt : c < n := Int.ofNat_lt.mp (by rw [hc_int]; exact Int.emod_lt_of_pos _ hn_pos)
  exact of_decide_eq_true (List.all_eq_true.mp hnofix c
    (List.mem_range'.mpr ⟨c - 1, by omega, by omega⟩)) (congrArg List.ofFn hfix_f)

private lemma hclosed_32_31 :
    (∀ v ∈ cycleSubgroup 31 32, (map^[30]) v = shiftZPow (-1) v) ∧ MinimalHClosedExp 31 32 30 :=
  let h := certify_hclosed_row (m := 31) (n := 32) 1 (α := 30) (β := -1) [2, 3, 5] (by decide)
  ⟨h.2.1, h.2.2⟩

private lemma hclosed_32_127 :
    (∀ v ∈ cycleSubgroup 127 32, (map^[126]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 127 32 126 :=
  let h := certify_hclosed_row (m := 127) (n := 32) 1 (α := 126) (β := -1) [2, 3, 3, 7] (by decide)
  ⟨h.2.1, h.2.2⟩

private lemma hclosed_32_191 :
    (∀ v ∈ cycleSubgroup 191 32, (map^[190]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 191 32 190 :=
  let h := certify_hclosed_row (m := 191) (n := 32) 1 (α := 190) (β := -1) [2, 5, 19] (by decide)
  ⟨h.2.1, h.2.2⟩

private lemma shift_32_31_bt :
    List.ofFn (fastCoeffMod 31 32 (1 + 30)) =
      List.ofFn (shiftCoeffMod 31 32 (-1) (fastCoeffMod 31 32 1)) := by decide

private lemma nofix_32_31 :
    (List.range' 1 31).all (fun c ↦
      decide (List.ofFn (fastCoeffMod 31 32 1) ≠
        List.ofFn (shiftCoeffMod 31 32 (c : ℤ) (fastCoeffMod 31 32 1)))) = true := by decide

private lemma shift_32_127_bt :
    List.ofFn (fastCoeffMod 127 32 (1 + 126)) =
      List.ofFn (shiftCoeffMod 127 32 (-1) (fastCoeffMod 127 32 1)) := by decide

private lemma nofix_32_127 :
    (List.range' 1 31).all (fun c ↦
      decide (List.ofFn (fastCoeffMod 127 32 1) ≠
        List.ofFn (shiftCoeffMod 127 32 (c : ℤ) (fastCoeffMod 127 32 1)))) = true := by decide

private lemma dvd_30_126_of_3937 {r : ℕ} {γ : ℤ}
    (hfor : ∀ v ∈ cycleSubgroup 3937 32, (map^[r]) v = shiftZPow γ v) :
    30 ∣ r ∧ 126 ∣ r :=
  ⟨dvd_of_minimalHClosedExp (by decide) (by decide) (by decide) (by decide)
      hclosed_32_31.1 hclosed_32_31.2 (forall_cycleSubgroup_dvd (m₁ := 31) ⟨127, rfl⟩ hfor),
    dvd_of_minimalHClosedExp (by decide) (by decide) (by decide) (by decide)
      hclosed_32_127.1 hclosed_32_127.2 (forall_cycleSubgroup_dvd (m₁ := 127) ⟨31, rfl⟩ hfor)⟩

private lemma minimalHClosedExp_32_3937 : MinimalHClosedExp 3937 32 1260 := by
  rw [minimalHClosedExp_def]
  refine ⟨by decide, fun r hr_pos hr_lt γ _ _ _ hfor ↦ ?_⟩
  obtain ⟨hd31, hd127⟩ := dvd_30_126_of_3937 hfor
  have hlcm : 630 ∣ r := by
    simpa only [show Nat.lcm 30 126 = 630 by decide] using Nat.lcm_dvd hd31 hd127
  rcases hlcm with ⟨t, rfl⟩
  obtain rfl : t = 1 := by omega
  have hm31 : (11 : ℤ) ≡ γ [ZMOD 32] := by
    refine modEq_of_shiftZPow_cycle_eq 31 32 1 30 (by decide) shift_32_31_bt nofix_32_31
      fun v hv ↦ ?_
    have h1 := forall_cycleSubgroup_dvd (m₁ := 31) ⟨127, rfl⟩ hfor v hv
    have h2 := forall_cycleSubgroup_map_iterate_of_mul (n := 32) hclosed_32_31.1 21
      (by decide : (21 : ℤ) * -1 ≡ 11 [ZMOD 32]) v hv
    rw [show 21 * 30 = 630 * 1 by decide] at h2; exact h2.symm.trans h1
  have hm127 : (-5 : ℤ) ≡ γ [ZMOD 32] := by
    refine modEq_of_shiftZPow_cycle_eq 127 32 1 126 (by decide) shift_32_127_bt nofix_32_127
      fun v hv ↦ ?_
    have h1 := forall_cycleSubgroup_dvd (m₁ := 127) ⟨31, rfl⟩ hfor v hv
    have h2 := forall_cycleSubgroup_map_iterate_of_mul (n := 32) hclosed_32_127.1 5
      (by decide : (5 : ℤ) * -1 ≡ -5 [ZMOD 32]) v hv
    rw [show 5 * 126 = 630 * 1 by decide] at h2; exact h2.symm.trans h1
  exact absurd (hm31.trans hm127.symm) (by decide)

private lemma not_isHClosed_32_3937 : ¬ IsHClosed 3937 32 := by
  intro hh
  obtain ⟨r, _, hr_shift⟩ :=
    (isHClosedSeq_iff_exists_iterate_eq_shift (basicTuple 3937 32)).mp (hh (basicTuple 3937 32))
  have hfor : ∀ v ∈ cycleSubgroup 3937 32, (map^[r]) v = shiftZPow 1 v := by
    have h0 := hr_shift _ ((mem_cycle_iff_exists_ge_len _ _).mpr ⟨maxLen 3937 32, le_rfl, rfl⟩)
    rw [← Function.iterate_add_apply, add_comm r (maxLen 3937 32)] at h0
    exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple (by simpa using h0)
  obtain ⟨⟨k, rfl⟩, ⟨j, hkj⟩⟩ := dvd_30_126_of_3937 hfor
  have hk : -(k : ℤ) ≡ 1 [ZMOD 32] := by
    refine modEq_of_shiftZPow_cycle_eq 31 32 1 30 (by decide) shift_32_31_bt nofix_32_31
      fun v hv ↦ ?_
    have h1 := forall_cycleSubgroup_dvd (m₁ := 31) ⟨127, rfl⟩ hfor v hv
    have h2 := forall_cycleSubgroup_map_iterate_mul_exp hclosed_32_31.1 k v hv
    rw [mul_comm k 30] at h2; simpa only [mul_neg, mul_one] using h2.symm.trans h1
  have hj : -(j : ℤ) ≡ 1 [ZMOD 32] := by
    refine modEq_of_shiftZPow_cycle_eq 127 32 1 126 (by decide) shift_32_127_bt nofix_32_127
      fun v hv ↦ ?_
    have h1 := forall_cycleSubgroup_dvd (m₁ := 127) ⟨31, rfl⟩ hfor v hv
    have h2 := forall_cycleSubgroup_map_iterate_mul_exp hclosed_32_127.1 j v hv
    rw [mul_comm j 126, ← hkj] at h2; simpa only [mul_neg, mul_one] using h2.symm.trans h1
  have h1 : (5 : ℤ) ≡ 5 * (-(k : ℤ)) [ZMOD 32] := by simpa using Int.ModEq.mul_left 5 hk.symm
  have h2 : (21 : ℤ) * (-(j : ℤ)) ≡ 21 [ZMOD 32] := by simpa using Int.ModEq.mul_left 21 hj
  rw [show (5 : ℤ) * (-(k : ℤ)) = 21 * (-(j : ℤ)) by omega] at h1
  exact absurd (h1.trans h2) (by decide)

/-- Row $(32, 3937)$: weakly $H$-closed, not $H$-closed, minimal $D^{1260} = H^{-10}$. -/
theorem weakly_hclosed_row_32_3937 :
    IsWeaklyHClosed 3937 32 ∧ ¬ IsHClosed 3937 32 ∧
      (∀ v ∈ cycleSubgroup 3937 32, (map^[1260]) v = shiftZPow (-10) v) ∧
      MinimalWeakHClosedExp 3937 32 1260 ∧ MinimalHClosedExp 3937 32 1260 := by
  have hstep : ∀ v ∈ cycleSubgroup 3937 32, (map^[1260]) v = shiftZPow (-10) v := by
    refine forall_cycleSubgroup_map_iterate_mul (m₁ := 31) (m₂ := 127) rfl (by decide) ?_ ?_
    · rw [show 1260 = 42 * 30 by decide]
      exact forall_cycleSubgroup_map_iterate_of_mul hclosed_32_31.1 42 (by decide)
    · rw [show 1260 = 10 * 126 by decide]
      exact forall_cycleSubgroup_map_iterate_of_mul hclosed_32_127.1 10 (by decide)
  exact ⟨isWeaklyHClosed_of_cycleSubgroup (by decide) (by decide) (by decide) (by decide) hstep,
    not_isHClosed_32_3937, hstep,
    minimalWeakHClosedExp_of_minimalHClosedExp minimalHClosedExp_32_3937,
    minimalHClosedExp_32_3937⟩

/-- Row $(32, 751967)$: weakly $H$-closed, not $H$-closed, minimal $D^{23940} = H^2$. -/
theorem weakly_hclosed_row_32_751967 :
    IsWeaklyHClosed 751967 32 ∧ ¬ IsHClosed 751967 32 ∧
      (∀ v ∈ cycleSubgroup 751967 32, (map^[23940]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 751967 32 23940 ∧ MinimalHClosedExp 751967 32 23940 := by
  have hstep : ∀ v ∈ cycleSubgroup 751967 32, (map^[23940]) v = shiftZPow 2 v := by
    refine forall_cycleSubgroup_map_iterate_mul (m₁ := 3937) (m₂ := 191) rfl (by decide) ?_ ?_
    · rw [show 23940 = 19 * 1260 by decide]
      exact forall_cycleSubgroup_map_iterate_of_mul weakly_hclosed_row_32_3937.2.2.1 19 (by decide)
    · rw [show 23940 = 126 * 190 by decide]
      exact forall_cycleSubgroup_map_iterate_of_mul hclosed_32_191.1 126 (by decide)
  have hminH : MinimalHClosedExp 751967 32 23940 := by
    rw [minimalHClosedExp_def]
    refine ⟨by decide, fun r hr_pos hr_lt γ _ _ _ hfor ↦ ?_⟩
    have hd3937 : 1260 ∣ r :=
      dvd_of_minimalHClosedExp (by decide) (by decide) (by decide) (by decide)
        weakly_hclosed_row_32_3937.2.2.1 weakly_hclosed_row_32_3937.2.2.2.2
        (forall_cycleSubgroup_dvd (m₁ := 3937) ⟨191, rfl⟩ hfor)
    have hd191 : 190 ∣ r := dvd_of_minimalHClosedExp (by decide) (by decide) (by decide) (by decide)
      hclosed_32_191.1 hclosed_32_191.2 (forall_cycleSubgroup_dvd (m₁ := 191) ⟨3937, rfl⟩ hfor)
    have hlcm : 23940 ∣ r := by
      simpa only [show Nat.lcm 1260 190 = 23940 by decide] using Nat.lcm_dvd hd3937 hd191
    have hle := Nat.le_of_dvd hr_pos hlcm; omega
  exact ⟨isWeaklyHClosed_of_cycleSubgroup (by decide) (by decide) (by decide) (by decide) hstep,
    not_isHClosed_of_dvd (⟨191, rfl⟩ : 3937 ∣ 751967) weakly_hclosed_row_32_3937.2.1,
    hstep, minimalWeakHClosedExp_of_minimalHClosedExp hminH, hminH⟩

end Length32

end Papers.arxiv_2502_03345
