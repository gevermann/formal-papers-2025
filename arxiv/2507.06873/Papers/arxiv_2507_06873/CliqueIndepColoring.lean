module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_06873.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SetFamily.Sperner
import PaperLib.Order.Chain.SymmetricChain

/-!
# Cliques, Independence, Perfection, and Coloring of Divisibility Relation Graphs

This file formalizes Section 2.4 of *On divisibility relation graphs* (`arXiv:2507.06873v1`)
under standard Lean axioms:

1. **Maximal cliques and clique number**: every inclusion-maximal clique in $D_n$ ($n > 0$) has
   cardinality $1 + \Omega(n)$ (`card_of_maximal_isClique_divisibilityGraph`), and
   $\omega(D_n) = 1 + \Omega(n)$ (`cliqueNum_divisibilityGraph`).
2. **Middle $\Omega$-layer and independence number**: the middle divisor layer
   `middleDivisorLayer n` is a maximum independent set in $D_n$ via symmetric chain
   decompositions of chain products (`isMaximumIndepSet_middleDivisorLayer`), yielding
   $\alpha(D_n) = |\{d \mid n : \Omega(d) = \lfloor \Omega(n) / 2 \rfloor\}|$
   (`indepNum_divisibilityGraph`).
3. **Berge perfection and chromatic number**: comparability graphs (`isPerfect_comparabilityGraph`)
   and $D_n$ (`isPerfect_divisibilityGraph`) are perfect, $\chi(D_n) = 1 + \Omega(n)$
   (`chromaticNumber_divisibilityGraph`), and `omegaColoring` provides an explicit proper
   $(1 + \Omega(n))$-coloring.
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Papers.arxiv_2507_06873

/-! ### Section 2.4: maximal cliques, middle-layer independence, perfection, and coloring -/

section CliquesIndepAndColoring

private def oneDivisor {n : ℕ} (hn : 0 < n) : n.divisors := ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
private def topDivisor {n : ℕ} (hn : 0 < n) : n.divisors := ⟨n, Nat.mem_divisors_self n hn.ne'⟩

private theorem adj_oneDivisor_of_ne {n : ℕ} (hn : 0 < n) {d : n.divisors}
    (hd : oneDivisor hn ≠ d) : (divisibilityGraph n).Adj (oneDivisor hn) d :=
  divisibilityGraph_adj_iff_ne.mpr ⟨hd, Or.inl (one_dvd _)⟩

private theorem adj_topDivisor_of_ne {n : ℕ} (hn : 0 < n) {d : n.divisors}
    (hd : topDivisor hn ≠ d) : (divisibilityGraph n).Adj (topDivisor hn) d :=
  divisibilityGraph_adj_iff_ne.mpr ⟨hd, Or.inr (Nat.dvd_of_mem_divisors d.2)⟩

private abbrev canonicalPrimeGet (n : ℕ) (i : Fin (factorizationType n).length) : ℕ :=
  (canonicalPrimeFactors n).get (i.cast (by rw [factorizationType_def, List.length_map]))

private theorem prime_canonicalPrimeGet (n : ℕ) (i : Fin (factorizationType n).length) :
    (canonicalPrimeGet n i).Prime :=
  prime_of_mem_canonicalPrimeFactors (n := n) (List.get_mem _ _)

private theorem injective_canonicalPrimeGet (n : ℕ) :
    Function.Injective (canonicalPrimeGet n) := fun _ _ hij ↦ by
  apply Fin.ext
  simpa using congr_arg Fin.val
    (List.nodup_iff_injective_get.mp (nodup_canonicalPrimeFactors n) hij)

private theorem cardFactors_lt_of_dvd_of_ne {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) (hne : a ≠ b) :
    ArithmeticFunction.cardFactors a < ArithmeticFunction.cardFactors b := by
  rcases hab with ⟨k, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hb
  have hk_pos : 0 < ArithmeticFunction.cardFactors k :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      (by have hk1 : k ≠ 1 := fun h1 ↦ hne (by rw [h1, mul_one]); omega)
  rw [ArithmeticFunction.cardFactors_mul ha0 hk0]; omega

private theorem cardFactors_le_of_mem_divisors {n : ℕ} (hn : 0 < n) (d : n.divisors) :
    ArithmeticFunction.cardFactors (d : ℕ) ≤ ArithmeticFunction.cardFactors n := by
  rcases eq_or_ne (d : ℕ) n with heq | hne
  · rw [heq]
  · exact (cardFactors_lt_of_dvd_of_ne hn.ne' (Nat.dvd_of_mem_divisors d.2) hne).le

private theorem cardFactors_ne_of_adj {n : ℕ} {a b : n.divisors}
    (hadj : (divisibilityGraph n).Adj a b) :
    ArithmeticFunction.cardFactors (a : ℕ) ≠ ArithmeticFunction.cardFactors (b : ℕ) := by
  rcases (divisibilityGraph_adj.mp hadj).2 with hab | hba
  · exact (cardFactors_lt_of_dvd_of_ne (Nat.pos_of_mem_divisors b.2).ne' hab
      (divisibilityGraph_adj.mp hadj).1).ne
  · exact (cardFactors_lt_of_dvd_of_ne (Nat.pos_of_mem_divisors a.2).ne' hba
      (divisibilityGraph_adj.mp hadj).1.symm).ne'

private theorem injOn_cardFactors_of_isClique {n : ℕ} {X : Set n.divisors}
    (hX : (divisibilityGraph n).IsClique X) :
    X.InjOn (fun d : n.divisors ↦ ArithmeticFunction.cardFactors (d : ℕ)) :=
  fun _ ha _ hb heq ↦ by_contra fun hne ↦ cardFactors_ne_of_adj (hX ha hb hne) heq

/-- Every clique `X` in `divisibilityGraph n` (`0 < n`) has cardinality at most
`1 + ArithmeticFunction.cardFactors n`. -/
theorem card_le_of_isClique_divisibilityGraph {n : ℕ} (hn : 0 < n) {X : Finset n.divisors}
    (hX : (divisibilityGraph n).IsClique (X : Set n.divisors)) :
    X.card ≤ 1 + ArithmeticFunction.cardFactors n := by
  have hsub : X.image (fun d : n.divisors ↦ ArithmeticFunction.cardFactors (d : ℕ)) ⊆
      Finset.range (1 + ArithmeticFunction.cardFactors n) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨d, _, rfl⟩
    have := cardFactors_le_of_mem_divisors hn d
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.card_image_of_injOn (injOn_cardFactors_of_isClique hX)]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-- Every inclusion-maximal clique `X` in `divisibilityGraph n` (`0 < n`) has cardinality
`1 + ArithmeticFunction.cardFactors n`. -/
theorem card_of_maximal_isClique_divisibilityGraph {n : ℕ} (hn : 0 < n) {X : Finset n.divisors}
    (hX : Maximal (divisibilityGraph n).IsClique (X : Set n.divisors)) :
    X.card = 1 + ArithmeticFunction.cardFactors n := by
  let f : n.divisors → ℕ := fun d ↦ ArithmeticFunction.cardFactors (d : ℕ)
  have hinj : (X : Set n.divisors).InjOn f := injOn_cardFactors_of_isClique hX.prop
  have hdvd_of_le : ∀ {u v : n.divisors}, u ∈ X → v ∈ X → f u ≤ f v → (u : ℕ) ∣ (v : ℕ) := by
    intro u v hu hv hle
    rcases eq_or_ne u v with rfl | huv
    · exact dvd_rfl
    · exact (divisibilityGraph_adj.mp (hX.prop hu hv huv)).2.resolve_right fun hd ↦ by
        have := cardFactors_lt_of_dvd_of_ne (Nat.pos_of_mem_divisors u.2).ne' hd
          (Subtype.coe_ne_coe.mpr huv).symm
        change f v < f u at this; omega
  have hv1_mem : oneDivisor hn ∈ X :=
    hX.2 (hX.prop.insert fun _ _ hne ↦ adj_oneDivisor_of_ne hn hne)
      (Set.subset_insert _ _) (Set.mem_insert _ _)
  have hvn_mem : topDivisor hn ∈ X :=
    hX.2 (hX.prop.insert fun _ _ hne ↦ adj_topDivisor_of_ne hn hne)
      (Set.subset_insert _ _) (Set.mem_insert _ _)
  have himg : X.image f = Finset.range (1 + ArithmeticFunction.cardFactors n) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨d, _, hd⟩ ↦ by
      dsimp only [f] at hd; have := cardFactors_le_of_mem_divisors hn d; omega, fun hk ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    let Slow := X.filter fun d ↦ f d < k
    let Shigh := X.filter fun d ↦ k < f d
    have hk0 : 0 < k := by
      have h0 := hnot (oneDivisor hn) hv1_mem
      simp only [f, oneDivisor, ArithmeticFunction.cardFactors_one] at h0; omega
    have hkN : k < ArithmeticFunction.cardFactors n := by
      have hN := hnot (topDivisor hn) hvn_mem
      dsimp only [f, topDivisor] at hN; omega
    obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image Slow f
      ⟨oneDivisor hn, Finset.mem_filter.mpr ⟨hv1_mem, by simp [f, oneDivisor, hk0]⟩⟩
    obtain ⟨b, hb_mem, hb_min⟩ := Finset.exists_min_image Shigh f
      ⟨topDivisor hn, Finset.mem_filter.mpr ⟨hvn_mem, hkN⟩⟩
    obtain ⟨haX, ha_lt⟩ := Finset.mem_filter.mp ha_mem
    obtain ⟨hbX, hb_gt⟩ := Finset.mem_filter.mp hb_mem
    rcases hdvd_of_le haX hbX (by omega) with ⟨m, hm_eq⟩
    have ha_pos : 0 < (a : ℕ) := Nat.pos_of_mem_divisors a.2
    have hb_pos : 0 < (b : ℕ) := Nat.pos_of_mem_divisors b.2
    have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm_eq; omega
    have hfb_eq : f b = f a + ArithmeticFunction.cardFactors m := by
      change ArithmeticFunction.cardFactors (b : ℕ) = _
      rw [hm_eq, ArithmeticFunction.cardFactors_mul ha_pos.ne' hm0]
    have hm_gt1 : 1 < m := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_gt1.ne'
    have hap_dvd_b : (a : ℕ) * p ∣ (b : ℕ) := hm_eq ▸ mul_dvd_mul_left (a : ℕ) (Nat.minFac_dvd m)
    let c : n.divisors :=
      ⟨(a : ℕ) * p, Nat.mem_divisors.mpr ⟨hap_dvd_b.trans (Nat.dvd_of_mem_divisors b.2), hn.ne'⟩⟩
    have hfc : f c = f a + 1 := by
      change ArithmeticFunction.cardFactors ((a : ℕ) * p) = _
      rw [ArithmeticFunction.cardFactors_mul ha_pos.ne' hp.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp]
    have hc_notMem : c ∉ X := fun hcX ↦ by
      have hfc_ne := hnot c hcX
      have hle := ha_max c (Finset.mem_filter.mpr ⟨hcX, by omega⟩); omega
    have hcl_ins : (divisibilityGraph n).IsClique (insert c (X : Set n.divisors)) := by
      refine hX.prop.insert fun z hzX _ ↦ ?_
      rcases lt_or_gt_of_ne (hnot z hzX) with hfz_lt | hfz_gt
      · have hle_z := ha_max z (Finset.mem_filter.mpr ⟨hzX, hfz_lt⟩)
        have hcz : (c : ℕ) ≠ (z : ℕ) := fun h ↦ by
          have : f c = f z := congr_arg ArithmeticFunction.cardFactors h; omega
        exact divisibilityGraph_adj.mpr ⟨hcz, Or.inr ((hdvd_of_le hzX haX hle_z).trans
          (dvd_mul_right _ _))⟩
      · have hge_z := hb_min z (Finset.mem_filter.mpr ⟨hzX, hfz_gt⟩)
        have hcz : (c : ℕ) ≠ (z : ℕ) := fun h ↦ by
          have : f c = f z := congr_arg ArithmeticFunction.cardFactors h; omega
        exact divisibilityGraph_adj.mpr ⟨hcz, Or.inl (hap_dvd_b.trans (hdvd_of_le hbX hzX hge_z))⟩
    exact hc_notMem (hX.2 hcl_ins (Set.subset_insert _ _) (Set.mem_insert _ _))
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- The clique number of `divisibilityGraph n` (`0 < n`) equals
`1 + ArithmeticFunction.cardFactors n`. -/
theorem cliqueNum_divisibilityGraph {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).cliqueNum = 1 + ArithmeticFunction.cardFactors n := by
  obtain ⟨X, hX⟩ := (divisibilityGraph n).maximumClique_exists
  rw [← (divisibilityGraph n).maximumClique_card_eq_cliqueNum X hX]
  exact card_of_maximal_isClique_divisibilityGraph hn (hX.isMaximalClique X)

/-- The middle $\Omega$-layer $\{d \mid n : \Omega(d) = \lfloor \Omega(n) / 2 \rfloor\}$ inside
`n.divisors`. -/
@[expose] def middleDivisorLayer (n : ℕ) : Finset n.divisors :=
  Finset.univ.filter fun d : n.divisors ↦
    ArithmeticFunction.cardFactors (d : ℕ) = ArithmeticFunction.cardFactors n / 2

/-- Explicit definition of `middleDivisorLayer`. -/
theorem middleDivisorLayer_def (n : ℕ) :
    middleDivisorLayer n = Finset.univ.filter fun d : n.divisors ↦
      ArithmeticFunction.cardFactors (d : ℕ) = ArithmeticFunction.cardFactors n / 2 := rfl

/-- Membership characterization for `middleDivisorLayer n`. -/
@[simp, grind =] theorem mem_middleDivisorLayer {n : ℕ} {d : n.divisors} :
    d ∈ middleDivisorLayer n ↔
      ArithmeticFunction.cardFactors (d : ℕ) = ArithmeticFunction.cardFactors n / 2 := by
  simp [middleDivisorLayer]

/-- The middle layer `middleDivisorLayer n` is an independent set in `divisibilityGraph n`. -/
theorem isIndepSet_middleDivisorLayer (n : ℕ) :
    (divisibilityGraph n).IsIndepSet (middleDivisorLayer n : Set n.divisors) := by
  intro a ha b hb _ hadj
  rw [Finset.mem_coe, mem_middleDivisorLayer] at ha hb
  exact cardFactors_ne_of_adj hadj (ha.trans hb.symm)

private theorem cardFactors_prod_prime_pow {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (b : Fin d → ℕ) : ArithmeticFunction.cardFactors (∏ i, p i ^ b i) = ∑ i, b i := by
  classical
  have step : ∀ s : Finset (Fin d), (∏ i ∈ s, p i ^ b i) ≠ 0 ∧
      ArithmeticFunction.cardFactors (∏ i ∈ s, p i ^ b i) = ∑ i ∈ s, b i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hpi0 : p i ^ b i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
      refine ⟨mul_ne_zero hpi0 ih.1, ?_⟩
      rw [ArithmeticFunction.cardFactors_mul hpi0 ih.1,
        ArithmeticFunction.cardFactors_apply_prime_pow (hp i), ih.2]
  exact (step Finset.univ).2

/-- For `0 < n`, `middleDivisorLayer n` is a maximum-cardinality independent set in
`divisibilityGraph n`. -/
theorem isMaximumIndepSet_middleDivisorLayer {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsMaximumIndepSet (middleDivisorLayer n) := by
  refine ⟨isIndepSet_middleDivisorLayer n, fun T hT ↦ ?_⟩
  let a : Fin (factorizationType n).length → ℕ := (factorizationType n).get
  have hp := prime_canonicalPrimeGet n
  have hinj := injective_canonicalPrimeGet n
  have hn_prod : n = ∏ i, canonicalPrimeGet n i ^ a i := prod_canonicalPrimeFactors_fin hn
  let iso := divisorPosetOrderIsoChainProd hp hinj hn_prod
  let φ : n.divisors ↪ ((i : Fin (factorizationType n).length) → Fin (a i + 1)) :=
    ⟨fun x ↦ iso ⟨x⟩, fun _ _ hxy ↦ DivisorPoset.mk.inj (iso.injective hxy)⟩
  have hsum_a : ∑ i, a i = ArithmeticFunction.cardFactors n := by
    rw [← cardFactors_prod_prime_pow hp a, ← hn_prod]
  have hrank : ∀ x : n.divisors,
      Order.chainProdRank a (φ x) = ArithmeticFunction.cardFactors (x : ℕ) := fun x ↦ by
    have hx_eq : (x : ℕ) = ∏ i, canonicalPrimeGet n i ^ (φ x i : ℕ) := by
      rw [← coe_divisorPosetOrderIsoChainProd_symm_apply hp hinj hn_prod (φ x)]
      exact congr_arg (fun z : DivisorPoset n ↦ (z.val : ℕ)) (iso.symm_apply_apply ⟨x⟩).symm
    rw [hx_eq, cardFactors_prod_prime_pow hp, Order.chainProdRank_def]
  have hanti : IsAntichain (· ≤ ·)
      ((T.map φ : Finset _) : Set ((i : Fin (factorizationType n).length) → Fin (a i + 1))) := by
    intro u hu v hv hne hle
    rcases Finset.mem_map.mp hu with ⟨x, hxT, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hyT, rfl⟩
    have hxy_ne : x ≠ y := fun h ↦ hne (congr_arg φ h)
    have hdvd : (x : ℕ) ∣ (y : ℕ) := DivisorPoset.le_iff.mp (iso.map_rel_iff.mp hle)
    exact hT hxT hyT hxy_ne (divisibilityGraph_adj_iff_ne.mpr ⟨hxy_ne, Or.inl hdvd⟩)
  have hle_layer := Order.card_antichain_le_chainProd a hanti
  have hmap_mid : (middleDivisorLayer n).map φ =
      Order.rankLayer (Order.chainProdRank a) ((∑ i, a i) / 2) := by
    ext y
    simp only [Finset.mem_map, mem_middleDivisorLayer, Order.mem_rankLayer_iff, hsum_a]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hrank x).trans hx, fun hy ↦ ?_⟩
    have hφ : φ (iso.symm y).val = y := iso.apply_symm_apply y
    exact ⟨(iso.symm y).val, by rw [← hrank, hφ]; exact hy, hφ⟩
  rw [Finset.card_map] at hle_layer
  rwa [← hmap_mid, Finset.card_map] at hle_layer

/-- For `0 < n`, `middleDivisorLayer n` is an inclusion-maximal independent set in
`divisibilityGraph n`. -/
theorem maximal_isIndepSet_middleDivisorLayer {n : ℕ} (hn : 0 < n) :
    Maximal (divisibilityGraph n).IsIndepSet (middleDivisorLayer n : Set n.divisors) :=
  (isMaximumIndepSet_middleDivisorLayer hn).isMaximalIndepSet (middleDivisorLayer n)

/-- For `0 < n`, the independence number of `divisibilityGraph n` equals
`(middleDivisorLayer n).card`. -/
theorem indepNum_divisibilityGraph {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).indepNum = (middleDivisorLayer n).card :=
  ((divisibilityGraph n).maximumIndepSet_card_eq_indepNum (middleDivisorLayer n)
    (isMaximumIndepSet_middleDivisorLayer hn)).symm

/-- Mirsky's theorem / Berge perfection for comparability graphs: for any partially ordered type
`P`, `Order.comparabilityGraph P` is perfect. -/
theorem isPerfect_comparabilityGraph (P : Type*) [PartialOrder P] :
    (Order.comparabilityGraph P).IsPerfect := by
  rw [SimpleGraph.isPerfect_iff]
  intro S hS; classical
  obtain ⟨F, rfl⟩ := hS.exists_finset_coe
  refine le_antisymm ?_ SimpleGraph.cliqueNum_le_chromaticNumber
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  let k := ((Order.comparabilityGraph P).induce (F : Set P)).cliqueNum
  have hcf : (F : Set P).IsChainFree k := by
    rw [Set.isChainFree_iff]; intro f hmono; by_contra hmem; push Not at hmem
    let emb : Fin (k + 1) ↪ (F : Set P) :=
      ⟨fun i ↦ ⟨f i, hmem i⟩, fun _ _ hij ↦ hmono.injective (Subtype.mk.inj hij)⟩
    let C : Finset (F : Set P) := Finset.univ.map emb
    have hcl : ((Order.comparabilityGraph P).induce (F : Set P)).IsClique (C : Set (F : Set P))
      := by
      intro x hx y hy hne
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
      change (Order.comparabilityGraph P).Adj (f i) (f j); rw [Order.comparabilityGraph_adj]
      exact (lt_or_gt_of_ne fun h ↦ hne (congr_arg emb h)).imp (hmono ·) (hmono ·)
    have hle : C.card ≤ k := hcl.card_le_cliqueNum
    simp only [C, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨A, _, hanti, hunion⟩ := Finset.isChainFree_coe_iff_exists_antichain_partition.mp hcf
  have hex : ∀ x : (F : Set P), ∃ i : Fin k, x.1 ∈ A i := fun x ↦ by
    simpa using (hunion.symm ▸ x.2 : x.1 ∈ Finset.univ.biUnion A)
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ Classical.choose (hex x)) fun hadj heq ↦ ?_⟩
  rename_i x y
  have hxi : x.1 ∈ A (Classical.choose (hex x)) := Classical.choose_spec (hex x)
  have hyi : y.1 ∈ A (Classical.choose (hex x)) := by rw [heq]; exact Classical.choose_spec (hex y)
  change (Order.comparabilityGraph P).Adj x.1 y.1 at hadj
  exact (Order.comparabilityGraph_adj.mp hadj).elim
    ((hanti (Classical.choose (hex x))).not_lt hxi hyi)
    ((hanti (Classical.choose (hex x))).not_lt hyi hxi)

/-- For every natural number `n`, the divisibility relation graph `divisibilityGraph n` is
perfect. -/
theorem isPerfect_divisibilityGraph (n : ℕ) : (divisibilityGraph n).IsPerfect :=
  (divisibilityGraphIsoComparability n).isPerfect_iff.mpr
    (isPerfect_comparabilityGraph (DivisorPoset n))

/-- Explicit proper `(1 + Ω(n))`-coloring of `divisibilityGraph n` (`0 < n`) sending each divisor
`d` to `Ω(d)`. -/
@[expose] def omegaColoring {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).Coloring (Fin (1 + ArithmeticFunction.cardFactors n)) :=
  SimpleGraph.Coloring.mk
    (fun d ↦ ⟨ArithmeticFunction.cardFactors (d : ℕ), by
      have := cardFactors_le_of_mem_divisors hn d; omega⟩)
    (by intro a b hadj heq; exact cardFactors_ne_of_adj hadj (congr_arg Fin.val heq))

/-- Value of `omegaColoring hn` at a divisor `d` is `ArithmeticFunction.cardFactors (d : ℕ)`. -/
@[simp, grind =] theorem omegaColoring_apply_val {n : ℕ} (hn : 0 < n) (d : n.divisors) :
    (omegaColoring hn d).val = ArithmeticFunction.cardFactors (d : ℕ) := rfl

/-- For `0 < n`, the chromatic number of `divisibilityGraph n` equals
`(1 + ArithmeticFunction.cardFactors n : ℕ)`. -/
theorem chromaticNumber_divisibilityGraph {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).chromaticNumber = (1 + ArithmeticFunction.cardFactors n : ℕ) := by
  let iso : (divisibilityGraph n).induce Set.univ ≃g divisibilityGraph n :=
    { toEquiv := Equiv.Set.univ n.divisors, map_rel_iff' := Iff.rfl }
  have hperf := SimpleGraph.isPerfect_iff.mp (isPerfect_divisibilityGraph n)
    (Set.toFinite (Set.univ : Set n.divisors))
  rwa [SimpleGraph.chromaticNumber_congr iso, SimpleGraph.cliqueNum_congr iso,
    cliqueNum_divisibilityGraph hn] at hperf

end CliquesIndepAndColoring

end Papers.arxiv_2507_06873
