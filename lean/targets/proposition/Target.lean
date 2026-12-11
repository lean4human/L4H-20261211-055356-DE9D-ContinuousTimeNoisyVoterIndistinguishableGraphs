import Mathlib

def wishpool_target_prop : Prop :=
  let Sample (V : Set ℕ) : Type :=
    (V → Bool) × (V → ℕ → ℝ × (Bool ⊕ V))
  let coordinate (V : Set ℕ) (i : V ⊕ (V × ℕ)) (ω : Sample V) :
      Bool ⊕ (ℝ × (Bool ⊕ V)) :=
    match i with
    | Sum.inl v => Sum.inl (ω.1 v)
    | Sum.inr j => Sum.inr (ω.2 j.1 j.2)
  let ringTime (V : Set ℕ) (ω : Sample V) (v : V) (k : ℕ) : ℝ :=
    Finset.sum (Finset.range (k + 1)) (fun j => (ω.2 v j).1)
  let followsUpdates (V : Set ℕ) (G : SimpleGraph V)
      (X : Sample V → V → ℝ → Bool) (ω : Sample V) : Prop :=
    (∀ (v : V) (k : ℕ), 0 < (ω.2 v k).1) ∧
    (∀ v : V, Filter.Tendsto (ringTime V ω v) Filter.atTop Filter.atTop) ∧
    (∀ (v : V) (t : ℝ), 0 ≤ t → t < ringTime V ω v 0 → X ω v t = ω.1 v) ∧
    (∀ (v : V) (k : ℕ) (t : ℝ),
      ringTime V ω v k ≤ t → t < ringTime V ω v (k + 1) →
        match (ω.2 v k).2 with
        | Sum.inl b => X ω v t = b
        | Sum.inr w =>
          G.Adj v w ∧
            ∃ s : ℝ, 0 ≤ s ∧ s < ringTime V ω v k ∧
              ∀ r : ℝ, s ≤ r → r < ringTime V ω v k → X ω v t = X ω w r)
  let isModel (V : Set ℕ) (G : SimpleGraph V) (ε : ℝ)
      (μ : MeasureTheory.Measure (Sample V)) (X : Sample V → V → ℝ → Bool) : Prop :=
    μ Set.univ = 1 ∧
    ProbabilityTheory.iIndepFun (coordinate V) μ ∧
    (∀ (v : V) (b : Bool), μ {ω | ω.1 v = b} = ENNReal.ofReal (1 / 2)) ∧
    (∀ (v : V) (k : ℕ) (t : ℝ), 0 ≤ t →
      (∀ b : Bool, μ {ω | t < (ω.2 v k).1 ∧ (ω.2 v k).2 = Sum.inl b} =
        ENNReal.ofReal (Real.exp (-t) * (ε / 2))) ∧
      (∀ w : V, G.Adj v w →
        μ {ω | t < (ω.2 v k).1 ∧ (ω.2 v k).2 = Sum.inr w} =
          ENNReal.ofReal (Real.exp (-t) * ((1 - ε) / (Nat.card (G.neighborSet v) : ℝ))))) ∧
    (∀ (v : V) (t : ℝ), Measurable (fun ω : Sample V => X ω v t)) ∧
    μ {ω | ¬ followsUpdates V G X ω} = 0
  let isGraph (V : Set ℕ) (G : SimpleGraph V) : Prop :=
    G.Connected ∧ (∀ v : V, (G.neighborSet v).Finite) ∧
      (∀ v : V, ∃ w : V, G.Adj v w)
  let Obs (n : ℕ) : Type := ↥(Set.Icc (0 : ℝ) (n : ℝ)) → Bool
  let rootTrace (V : Set ℕ) (X : Sample V → V → ℝ → Bool)
      (u : V) (n : ℕ) (ω : Sample V) : Obs n :=
    fun t => X ω u t.val
  ∃ (V W : Set ℕ) (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) (ε : ℝ),
    isGraph V G ∧ isGraph W H ∧ 0 < ε ∧ ε < 1 ∧
    (¬ ∃ e : V ≃ W, (∀ x y : V, G.Adj x y ↔ H.Adj (e x) (e y)) ∧ e u = v) ∧
    ∃ (μ : MeasureTheory.Measure (Sample V)) (ν : MeasureTheory.Measure (Sample W))
      (X : Sample V → V → ℝ → Bool) (Y : Sample W → W → ℝ → Bool),
      isModel V G ε μ X ∧ isModel W H ε ν Y ∧
      ¬ ∃ A : (n : ℕ) → Set (Obs n),
        (∀ n, MeasurableSet (A n)) ∧
        Filter.Tendsto (fun n : ℕ => μ {ω | rootTrace V X u n ω ∈ A n})
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun n : ℕ => ν {ω | rootTrace W Y v n ω ∈ A n})
          Filter.atTop (nhds 0)
