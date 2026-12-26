import Mathlib

open scoped BigOperators

/-- Li–Scholin–Zhang, arXiv:2612.27125v1, §5, PDF page 10.
The first question asks for a bound on the number of settings in Theorem 1.
Block settings and outcomes are indexed by the subtype of sites in the block. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), 2 ≤ n → (∀ i, 0 < d i) →
    let Site := Fin n
    let JointOutcome := (i : Site) → Fin (d i)
    let Cut := {S : Finset Site // S.Nonempty ∧ (Finset.univ \ S).Nonempty}
    let BlockSite := fun S : Finset Site => {i : Site // i ∈ S}
    let BlockOutcome := fun S : Finset Site => (i : BlockSite S) → Fin (d i.1)
    let restrictOutcome := fun (S : Finset Site) (a : JointOutcome)
      (i : BlockSite S) => a i.1
    ∃ (B : ℕ), 0 < B ∧
      ∀ (ψ : JointOutcome → ℂ),
        (∑ i : JointOutcome, Complex.normSq (ψ i)) = 1 →
        (∀ c : Cut,
          ¬ ∃ (u : BlockOutcome c.1 → ℂ)
              (v : BlockOutcome (Finset.univ \ c.1) → ℂ),
            ∀ a, ψ a = u (restrictOutcome c.1 a) *
              v (restrictOutcome (Finset.univ \ c.1) a)) →
        let JointSetting := Site → Fin B
        let BlockSetting := fun S : Finset Site => BlockSite S → Fin B
        let restrictSetting := fun (S : Finset Site) (x : JointSetting)
          (i : BlockSite S) => x i.1
        let BlockResponse := fun S : Finset Site =>
          BlockSetting S → BlockOutcome S → ℝ
        let nonsignaling := fun (S : Finset Site) (q : BlockResponse S) =>
          (∀ x a, 0 ≤ q x a) ∧
          (∀ x, (∑ a : BlockOutcome S, q x a) = 1) ∧
          (∀ (T : Finset (BlockSite S)) (x y : BlockSetting S)
              (b : BlockOutcome S),
            (∀ i ∈ T, x i = y i) →
            (∑ a : BlockOutcome S, if T.filter (fun i => a i = b i) = T
              then q x a else 0) =
              ∑ a : BlockOutcome S, if T.filter (fun i => a i = b i) = T
                then q y a else 0)
        let ns2 := fun (p : JointSetting → JointOutcome → ℝ) =>
          ∃ (count : ℕ) (weight : Fin count → ℝ) (cut : Fin count → Cut)
            (left : (h : Fin count) → BlockResponse (cut h).1)
            (right : (h : Fin count) → BlockResponse (Finset.univ \ (cut h).1)),
            (∀ h, 0 ≤ weight h) ∧
            (∑ h : Fin count, weight h) = 1 ∧
            (∀ h, nonsignaling (cut h).1 (left h)) ∧
            (∀ h, nonsignaling (Finset.univ \ (cut h).1) (right h)) ∧
            ∀ x a, p x a = ∑ h : Fin count,
              weight h *
                left h (restrictSetting (cut h).1 x) (restrictOutcome (cut h).1 a) *
                right h (restrictSetting (Finset.univ \ (cut h).1) x)
                  (restrictOutcome (Finset.univ \ (cut h).1) a)
        ∃ basis : (i : Site) → Fin B → Fin (d i) → Fin (d i) → ℂ,
          (∀ (i : Site) (x : Fin B) (a b : Fin (d i)),
            (∑ j : Fin (d i), star (basis i x a j) * basis i x b j) =
              (if a = b then (1 : ℂ) else 0)) ∧
          ¬ ns2 (fun x a =>
            Complex.normSq (∑ j : JointOutcome,
              (∏ i : Site, star (basis i (x i) (a i) (j i))) * ψ j))
