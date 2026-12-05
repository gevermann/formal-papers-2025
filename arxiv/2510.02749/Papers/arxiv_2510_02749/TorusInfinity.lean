module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Papers.arxiv_2510_02749.Preliminaries

import Papers.arxiv_2510_02749.ConjectureAndClose

/-!
# Infinite Strong-Product Theorem for Strong Toruses

Formalization of Theorem 3.6 of Bujtás, Iršič Chenoweth,
Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in strong products"*
(`arXiv:2510.02749`). For $n \le 2d + 3$, the proof directly projects a finite $\gamma_d^p$-set of
$C_m \boxtimes C_n$ onto the first coordinate, avoiding wraparound of the $2d + 1$ cyclic strips.

## Main declarations

- `Papers.arxiv_2510_02749.theorem_3_6`: unconditional verification on strong toruses,
  $\gamma_d^p(C_m) = \infty \implies \gamma_d^p(C_m \boxtimes C_n) = \infty$ for $m, n \ge 3$.
- `Papers.arxiv_2510_02749.theorem_3_6_right`: symmetric form when
  $\gamma_d^p(C_n) = \infty$.

## Source correspondence

- `\label{thm:strong-torus-infinity}` (Theorem 3.6): `theorem_3_6`, `theorem_3_6_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

private def stripFinset (n len : ℕ) (i : Fin n) : Finset (Fin n) :=
  if h : len ≤ n then
    (Finset.univ : Finset (Fin len)).image fun c ↦ i + ⟨c.val, by omega⟩
  else ∅

private lemma mem_stripFinset_iff {n len : ℕ} (hle : len ≤ n) (i y : Fin n) :
    y ∈ stripFinset n len i ↔ ∃ c : Fin len, y = i + ⟨c.val, by omega⟩ := by
  simp [stripFinset, hle, eq_comm]

private lemma stripFinset_subset_stripFinset {n : ℕ} (len₁ len₂ : ℕ)
    (h12 : len₁ ≤ len₂) (h2n : len₂ ≤ n) (i : Fin n) :
    stripFinset n len₁ i ⊆ stripFinset n len₂ i := by
  intro y hy
  rw [mem_stripFinset_iff (h12.trans h2n)] at hy
  rw [mem_stripFinset_iff h2n]
  obtain ⟨c, rfl⟩ := hy
  exact ⟨⟨c.val, by omega⟩, rfl⟩

private lemma sum_card_filter_stripFinset {α : Type*} {n len : ℕ} [NeZero n]
    (hle : len ≤ n) (S : Finset α) (proj : α → Fin n) :
    (∑ i : Fin n, (S.filter fun x ↦ proj x ∈ stripFinset n len i).card) =
      S.card * len := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hpt : ∀ x ∈ S,
      (∑ i : Fin n, if proj x ∈ stripFinset n len i then 1 else 0) = len := by
    intro x _
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ proj x ∈ stripFinset n len i) =
        (Finset.univ : Finset (Fin len)).image
          fun c ↦ proj x - ⟨c.val, by omega⟩ := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image, mem_stripFinset_iff hle]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [hc, add_sub_cancel_right]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, (sub_add_cancel (proj x) ⟨c.val, by omega⟩).symm⟩
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ heq
      have h1 : (⟨c₁.val, by omega⟩ : Fin n) = ⟨c₂.val, by omega⟩ :=
        sub_right_inj.mp heq
      exact Fin.ext (Fin.mk.inj h1)
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]

private lemma cycleDist_le_of_mem_stripFinset {n p : ℕ} [NeZero n] (hp1 : p + 1 ≤ n)
    {i y₁ y₂ : Fin n} (hy₁ : y₁ ∈ stripFinset n (p + 1) i)
    (hy₂ : y₂ ∈ stripFinset n (p + 1) i) :
    cycleDist n y₁ y₂ ≤ p := by
  rw [mem_stripFinset_iff hp1] at hy₁ hy₂
  obtain ⟨c₁, rfl⟩ := hy₁
  obtain ⟨c₂, rfl⟩ := hy₂
  rw [cycleDist_def]
  let a₁ : Fin n := ⟨c₁.val, by omega⟩
  let a₂ : Fin n := ⟨c₂.val, by omega⟩
  rcases le_total c₁.val c₂.val with hc | hc
  · refine (min_le_left _ _).trans ?_
    have hsub : (i + a₂) - (i + a₁) = a₂ - a₁ := by abel
    rw [hsub, Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hc)]
    dsimp [a₁, a₂]
    omega
  · refine (min_le_right _ _).trans ?_
    have hsub : (i + a₁) - (i + a₂) = a₁ - a₂ := by abel
    rw [hsub, Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hc)]
    dsimp [a₁, a₂]
    omega

private lemma mem_stripFinset_of_cycleDist_le {n d : ℕ} [NeZero n] (hd : 2 * d + 1 ≤ n)
    {i y : Fin n} (hdist : cycleDist n (i + ⟨d, by omega⟩) y ≤ d) :
    y ∈ stripFinset n (2 * d + 1) i := by
  rw [mem_stripFinset_iff hd]
  rw [cycleDist_def] at hdist
  set mid : Fin n := i + ⟨d, by omega⟩
  rcases min_le_iff.mp hdist with h1 | h2
  · set δ := (y - mid).val
    have hδ : δ ≤ d := h1
    have hymid : y - mid = ⟨δ, by omega⟩ := Fin.ext rfl
    have hy_eq : y = i + ⟨d + δ, by omega⟩ := by
      calc y = (y - mid) + mid := (sub_add_cancel y mid).symm
        _ = ⟨δ, by omega⟩ + (i + ⟨d, by omega⟩) := by rw [hymid]
        _ = i + (⟨d, by omega⟩ + ⟨δ, by omega⟩) := by abel
        _ = i + ⟨d + δ, by omega⟩ := by
            congr 1
            ext
            simp only [Fin.val_add, Nat.mod_eq_of_lt (by omega : d + δ < n)]
    exact ⟨⟨d + δ, by omega⟩, hy_eq⟩
  · set δ := (mid - y).val
    have hδ : δ ≤ d := h2
    have hmidy : mid - y = ⟨δ, by omega⟩ := Fin.ext rfl
    have hy_eq : y = i + ⟨d - δ, by omega⟩ := by
      calc y = mid - (mid - y) := (sub_sub_cancel mid y).symm
        _ = (i + ⟨d, by omega⟩) - ⟨δ, by omega⟩ := by rw [hmidy]
        _ = i + (⟨d, by omega⟩ - ⟨δ, by omega⟩) := add_sub_assoc i _ _
        _ = i + ⟨d - δ, by omega⟩ := by
            congr 1
            ext
            rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hδ)]
    exact ⟨⟨d - δ, by omega⟩, hy_eq⟩

private lemma isPacking_fst_of_cycleDist_le {m n p : ℕ}
    {T : Finset (Fin m × Fin n)}
    (hTpack : (cycleGraph m ⊠ cycleGraph n).IsPacking p (T : Set (Fin m × Fin n)))
    (hy : ∀ u ∈ T, ∀ v ∈ T, cycleDist n u.2 v.2 ≤ p) :
    (cycleGraph m).IsPacking p ((T.image Prod.fst) : Set (Fin m)) := by
  rw [isPacking_iff]
  intro x₁ hx₁ x₂ hx₂ hxne
  obtain ⟨⟨a₁, b₁⟩, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁)
  obtain ⟨⟨a₂, b₂⟩, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₂)
  have hne : (a₁, b₁) ≠ (a₂, b₂) := fun heq ↦ hxne (congrArg Prod.fst heq)
  have hp1 := hTpack (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
  dsimp only at hp1
  rw [edist_strongProd] at hp1
  have hy_lt : (cycleGraph n).edist b₁ b₂ < ((p + 1 : ℕ) : ℕ∞) := by
    rw [edist_cycleGraph, Nat.cast_lt]
    exact Nat.lt_succ_of_le (hy (a₁, b₁) h₁ (a₂, b₂) h₂)
  by_contra hlt
  push Not at hlt
  exact (not_le_of_gt (max_lt hlt hy_lt)) hp1

private lemma torus_strip_pack_card_le {m n d p : ℕ} (hm : 3 ≤ m)
    (hp_lt : p < 2 * d) (hm2 : 2 * d + 2 ≤ m) (hp1_n : p + 1 ≤ n)
    {S : Finset (Fin m × Fin n)}
    (hSpack : (cycleGraph m ⊠ cycleGraph n).IsPacking p (S : Set (Fin m × Fin n)))
    (i : Fin n) :
    (S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i).card ≤ m / (p + 1) := by
  have : NeZero n := ⟨by omega⟩
  let SB := S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i
  have hy_strip : ∀ u ∈ SB, ∀ v ∈ SB, cycleDist n u.2 v.2 ≤ p := by
    intro u hu v hv
    rw [Finset.mem_filter] at hu hv
    exact cycleDist_le_of_mem_stripFinset hp1_n hu.2 hv.2
  have hSB_sub : (SB : Set (Fin m × Fin n)) ⊆ S :=
    Finset.coe_subset.mpr (Finset.filter_subset _ S)
  have hinj : Set.InjOn Prod.fst (SB : Set (Fin m × Fin n)) := by
    intro u hu v hv hfst
    by_contra hne
    have hp1 := hSpack (hSB_sub hu) (hSB_sub hv) hne
    dsimp only at hp1
    rw [edist_strongProd, hfst, edist_self] at hp1
    have hy_le : (cycleGraph n).edist u.2 v.2 ≤ (p : ℕ∞) := by
      rw [edist_cycleGraph, Nat.cast_le]
      exact hy_strip u hu v hv
    have hmax : max (0 : ℕ∞) ((cycleGraph n).edist u.2 v.2) < ((p + 1 : ℕ) : ℕ∞) := by
      refine max_lt (by exact_mod_cast Nat.succ_pos p) ?_
      exact lt_of_le_of_lt hy_le (by exact_mod_cast Nat.lt_succ_self p)
    exact (not_le_of_gt hmax) hp1
  have hpack_fst := isPacking_fst_of_cycleDist_le (hSpack.subset hSB_sub) hy_strip
  have : NeZero m := ⟨by omega⟩
  have hmul := card_mul_le_of_isPacking_cycleGraph (by omega : p < m) hpack_fst
  rw [Finset.card_image_of_injOn hinj] at hmul
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mpr hmul

private lemma torus_strip_diff_pos {m n d p : ℕ}
    (hGm : (cycleGraph m).packingDomNum d p = ⊤)
    (hdn : 2 * d + 1 ≤ n) (hp_lt : p < 2 * d)
    {S : Finset (Fin m × Fin n)}
    (hS : (cycleGraph m ⊠ cycleGraph n).IsDistPackingDomSet d p (S : Set (Fin m × Fin n)))
    (i : Fin n) :
    1 ≤ ((S.filter fun v ↦ v.2 ∈ stripFinset n (2 * d + 1) i) \
      (S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i)).card := by
  have : NeZero n := ⟨by omega⟩
  let SA := S.filter fun v ↦ v.2 ∈ stripFinset n (2 * d + 1) i
  let SB := S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i
  by_contra hno
  change ¬ 1 ≤ (SA \ SB).card at hno
  have hcard0 : (SA \ SB).card = 0 := by omega
  have hsub_AB : SA ⊆ SB :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
  have hSA_dom : (cycleGraph m).IsDistDominatingSet d ((SA.image Prod.fst) : Set (Fin m)) := by
    intro x
    obtain ⟨⟨x', y'⟩, hmem, hdist⟩ := hS.1 (x, i + ⟨d, by omega⟩)
    rw [edist_strongProd, max_le_iff] at hdist
    have hy' : cycleDist n (i + ⟨d, by omega⟩) y' ≤ d := by
      simpa [edist_cycleGraph] using hdist.2
    have hxySA : (x', y') ∈ SA := Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp hmem, mem_stripFinset_of_cycleDist_le hdn hy'⟩
    exact ⟨x', Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxySA), hdist.1⟩
  have hSB_dom : (cycleGraph m).IsDistDominatingSet d ((SB.image Prod.fst) : Set (Fin m)) :=
    hSA_dom.mono (Finset.coe_subset.mpr (Finset.image_subset_image hsub_AB))
  have hSB_pack : (cycleGraph m).IsPacking p ((SB.image Prod.fst) : Set (Fin m)) := by
    refine isPacking_fst_of_cycleDist_le
      (hS.2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ S))) fun u hu v hv ↦ ?_
    rw [Finset.mem_filter] at hu hv
    exact cycleDist_le_of_mem_stripFinset (by omega) hu.2 hv.2
  have hle := packingDomNum_le_card (SB.image Prod.fst) ⟨hSB_dom, hSB_pack⟩
  rw [hGm, top_le_iff] at hle
  exact ENat.natCast_ne_top _ hle

private lemma torus_strip_sdiff_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (len₁ len₂ : ℕ) [NeZero n] (h12 : len₁ ≤ len₂) (h2n : len₂ ≤ n)
    (S : Finset α) (proj : α → Fin n) :
    (∑ i : Fin n, ((S.filter fun x ↦ proj x ∈ stripFinset n len₂ i) \
      (S.filter fun x ↦ proj x ∈ stripFinset n len₁ i)).card) =
      S.card * (len₂ - len₁) := by
  have hsub : ∀ i : Fin n,
      ((S.filter fun x ↦ proj x ∈ stripFinset n len₂ i) \
        (S.filter fun x ↦ proj x ∈ stripFinset n len₁ i)).card +
      (S.filter fun x ↦ proj x ∈ stripFinset n len₁ i).card =
      (S.filter fun x ↦ proj x ∈ stripFinset n len₂ i).card := by
    intro i
    refine Finset.card_sdiff_add_card_eq_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, stripFinset_subset_stripFinset len₁ len₂ h12 h2n i hx.2⟩
  have hsum_eq :
      (∑ i : Fin n, ((S.filter fun x ↦ proj x ∈ stripFinset n len₂ i) \
        (S.filter fun x ↦ proj x ∈ stripFinset n len₁ i)).card) +
      (∑ i : Fin n, (S.filter fun x ↦ proj x ∈ stripFinset n len₁ i).card) =
      ∑ i : Fin n, (S.filter fun x ↦ proj x ∈ stripFinset n len₂ i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsub i
  rw [sum_card_filter_stripFinset (h12.trans h2n) S proj,
    sum_card_filter_stripFinset h2n S proj] at hsum_eq
  have hmul_sub : S.card * len₂ - S.card * len₁ = S.card * (len₂ - len₁) :=
    (Nat.mul_sub_left_distrib S.card len₂ len₁).symm
  omega

private lemma torus_rad_gt_case {m n d p : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hp : 2 * d + 1 ≤ p) (hGm : (cycleGraph m).packingDomNum d p = ⊤) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p = ⊤ := by
  have hm2 : 2 * d + 2 ≤ m := by
    by_contra hlt
    have h1 := packingDomNum_cycleGraph_of_le m d p hm (by omega)
    rw [hGm] at h1
    exact ENat.one_ne_top h1.symm
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph m ⊠ cycleGraph n).Connected :=
    PaperLib.SimpleGraph.Connected.strongProd
      (connected_cycleGraph (by omega)) (connected_cycleGraph (by omega))
  have hrad : (d : ℕ∞) < (cycleGraph m ⊠ cycleGraph n).radius := by
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).radius := by
      refine le_iInf fun ⟨x, y⟩ ↦ ?_
      calc ((d + 1 : ℕ) : ℕ∞)
          ≤ ((m / 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
        _ = ((cycleGraph m).dist x (cycleAntipodeIso m x) : ℕ∞) := by
            rw [dist_cycleGraph_cycleAntipodeIso]
        _ = (cycleGraph m).edist x (cycleAntipodeIso m x) := by
            rw [dist_cycleGraph, edist_cycleGraph]
        _ ≤ max ((cycleGraph m).edist x (cycleAntipodeIso m x)) ((cycleGraph n).edist y y) :=
            le_max_left _ _
        _ = (cycleGraph m ⊠ cycleGraph n).edist (x, y) (cycleAntipodeIso m x, y) :=
            (edist_strongProd (cycleGraph m) (cycleGraph n)
              (x, y) (cycleAntipodeIso m x, y)).symm
        _ ≤ (cycleGraph m ⊠ cycleGraph n).eccent (x, y) :=
            edist_le_eccent
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d)) hle
  exact packingDomNum_eq_top_of_radius_gt hconn hrad hp

/-- For any two cycles $C_m$ and $C_n$ ($m, n \ge 3$), if $\gamma_d^p(C_m) = \infty$, then
$\gamma_d^p(C_m \boxtimes C_n) = \infty$. -/
theorem theorem_3_6 {m n d p : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hGm : (cycleGraph m).packingDomNum d p = ⊤) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p = ⊤ := by
  by_cases hp_ge : 2 * d + 1 ≤ p
  · exact torus_rad_gt_case hm hn hp_ge hGm
  by_cases hp_eq : p = 2 * d
  · subst hp_eq
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact remark_3_2_two_mul (cycleGraph m) (cycleGraph n) d hGm
  by_cases hp_le : p ≤ d
  · exact False.elim ((observation_2_2_iii (cycleGraph m) hp_le).ne hGm)
  have hd_lt_p : d < p := by omega
  have hp_lt_2d : p < 2 * d := by omega
  have hm2 : 2 * d + 2 ≤ m := by
    by_contra hlt
    have h1 := packingDomNum_cycleGraph_of_le m d p hm (by omega)
    rw [hGm] at h1
    exact ENat.one_ne_top h1.symm
  by_contra hne_top
  have hlt : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p < ⊤ := lt_top_iff_ne_top.mpr hne_top
  obtain ⟨S, hS, _⟩ := exists_isDistPackingDomSet_finset_card_eq hlt
  by_cases hn_le : n ≤ 2 * d + 3
  · have hy_le : ∀ u ∈ S, ∀ v ∈ S, cycleDist n u.2 v.2 ≤ p := fun u _ v _ ↦ by
      have hhalf := cycleDist_le_half u.2 v.2
      omega
    have hS₁_dom : (cycleGraph m).IsDistDominatingSet d ((S.image Prod.fst) : Set (Fin m)) := by
      intro x
      obtain ⟨⟨x', y'⟩, hmem, hdist⟩ := hS.1 (x, ⟨0, by omega⟩)
      rw [edist_strongProd, max_le_iff] at hdist
      exact ⟨x', Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hmem)), hdist.1⟩
    have hS₁_pack := isPacking_fst_of_cycleDist_le hS.2 hy_le
    have hle := packingDomNum_le_card (S.image Prod.fst) ⟨hS₁_dom, hS₁_pack⟩
    rw [hGm, top_le_iff] at hle
    exact ENat.natCast_ne_top _ hle
  · have hdn : 2 * d + 1 ≤ n := by omega
    have hp1_n : p + 1 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hsumB : S.card * (p + 1) ≤ n * (m / (p + 1)) := by
      calc S.card * (p + 1)
          = ∑ i : Fin n, (S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i).card :=
            (sum_card_filter_stripFinset hp1_n S Prod.snd).symm
        _ ≤ ∑ _i : Fin n, (m / (p + 1)) :=
            Finset.sum_le_sum fun i _ ↦
              torus_strip_pack_card_le hm hp_lt_2d hm2 hp1_n hS.2 i
        _ = n * (m / (p + 1)) := by simp
    have hsum_diff :
        (∑ i : Fin n, ((S.filter fun v ↦ v.2 ∈ stripFinset n (2 * d + 1) i) \
          (S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i)).card) =
          S.card * (2 * d - p) := by
      rw [torus_strip_sdiff_sum (p + 1) (2 * d + 1) (by omega) hdn S Prod.snd]
      congr 1
      omega
    have hsumA : n ≤ S.card * (2 * d - p) := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, ((S.filter fun v ↦ v.2 ∈ stripFinset n (2 * d + 1) i) \
              (S.filter fun v ↦ v.2 ∈ stripFinset n (p + 1) i)).card :=
            Finset.sum_le_sum fun i _ ↦ torus_strip_diff_pos hGm hdn hp_lt_2d hS i
        _ = S.card * (2 * d - p) := hsum_diff
    have hprod : n * (p + 1) ≤ n * ((m / (p + 1)) * (2 * d - p)) := by
      calc n * (p + 1)
          ≤ (S.card * (2 * d - p)) * (p + 1) := Nat.mul_le_mul_right (p + 1) hsumA
        _ = (S.card * (p + 1)) * (2 * d - p) := by ring
        _ ≤ (n * (m / (p + 1))) * (2 * d - p) := Nat.mul_le_mul_right (2 * d - p) hsumB
        _ = n * ((m / (p + 1)) * (2 * d - p)) := by ring
    have hp_le_mul : p + 1 ≤ (m / (p + 1)) * (2 * d - p) :=
      Nat.le_of_mul_le_mul_left hprod (by omega)
    set q := m / (2 * d + 1)
    set r := m % (2 * d + 1)
    have hdiv_m : q * (2 * d + 1) + r = m := by
      have h := Nat.div_add_mod m (2 * d + 1)
      rw [Nat.mul_comm] at h
      exact h
    have hr_le : r ≤ 2 * d := Nat.lt_succ_iff.mp (Nat.mod_lt m (by omega))
    have hthm24 := theorem_2_4_nat m d p hm (by omega) hm2
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      have hm_eq : m = q * (2 * d + 1) := by omega
      have hceil : (m + 2 * d) / (2 * d + 1) = q := by
        rw [hm_eq, Nat.mul_comm q (2 * d + 1), Nat.mul_add_div (by omega)]
        simp [Nat.div_eq_of_lt (by omega : 2 * d < 2 * d + 1)]
      have hcond : ((m + 2 * d) / (2 * d + 1)) * (p + 1) ≤ m := by
        rw [hceil, hm_eq]
        exact Nat.mul_le_mul_left q (by omega)
      split_ifs at hthm24
      rw [hGm] at hthm24
      exact ENat.natCast_ne_top _ hthm24.symm
    have hceil_succ : (m + 2 * d) / (2 * d + 1) = q + 1 := by
      have hmul_q : (2 * d + 1) * (q + 1) = q * (2 * d + 1) + (2 * d + 1) := by ring
      have hm2d : m + 2 * d = (r - 1) + (2 * d + 1) * (q + 1) := by omega
      rw [hm2d, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega : r - 1 < 2 * d + 1), zero_add]
    have hm_lt : m < (q + 1) * (p + 1) := by
      by_contra hlt_m
      have hcond : ((m + 2 * d) / (2 * d + 1)) * (p + 1) ≤ m := by
        rw [hceil_succ]
        exact Nat.le_of_not_lt hlt_m
      split_ifs at hthm24
      rw [hGm] at hthm24
      exact ENat.natCast_ne_top _ hthm24.symm
    have hq_le_m : q * (p + 1) ≤ m := by
      calc q * (p + 1) ≤ q * (2 * d + 1) := Nat.mul_le_mul_left q (by omega)
        _ ≤ m := by omega
    have hdiv_eq : m / (p + 1) = q := by
      have h1 : q ≤ m / (p + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hq_le_m
      have h2 : m / (p + 1) < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hm_lt
      omega
    rw [hdiv_eq] at hp_le_mul
    have hmul_sum : q * (p + 1) + q * (2 * d - p) = q * (2 * d + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hqp1_succ : (q + 1) * (p + 1) = q * (p + 1) + (p + 1) := by ring
    omega

/-- Right-factor infinite strong-torus property: for cycles $C_m$ and $C_n$ ($m, n \ge 3$), if
$\gamma_d^p(C_n) = \infty$, then $\gamma_d^p(C_m \boxtimes C_n) = \infty$. -/
theorem theorem_3_6_right {m n d p : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hGn : (cycleGraph n).packingDomNum d p = ⊤) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p = ⊤ := by
  rw [(Iso.strongProdComm (G := cycleGraph m) (H := cycleGraph n)).packingDomNum_eq]
  exact theorem_3_6 hn hm hGn

private lemma packingDomNum_cycleGraph_six_two_three_torus :
    (cycleGraph 6).packingDomNum 2 3 = ⊤ := by
  rw [theorem_2_4_nat 6 2 3 (by decide) (by decide) (by decide)]
  decide

private lemma packingDomNum_cycleGraph_six_strongProd_cycleGraph_seven :
    (cycleGraph 6 ⊠ cycleGraph 7).packingDomNum 2 3 = ⊤ :=
  theorem_3_6 (by decide) (by decide) packingDomNum_cycleGraph_six_two_three_torus

end Papers.arxiv_2510_02749

end
