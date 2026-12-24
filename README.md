# spaceflight-math-lean

宇宙航行に使われる数学を、[Lean 4](https://lean-lang.org) で機械検証した定理集です。
Machine-checked mathematics for spaceflight, in Lean 4 with Mathlib.

A machine-readable index of all theorems is in [`theorems.json`](theorems.json).

## 日本語

### 何を証明したか

人工衛星の代表的な姿勢制御（クォータニオン・フィードバック）について、次の2つを証明しました。

1. **必ず止まる** (`attitude_control_converges`): どんな姿勢から、どんな速さで回転していても、衛星は必ず目標姿勢に向き、回転が止まります。
2. **そのような運動は必ず存在する** (`exists_controlled_motion`): どの初期状態からも、制御された運動が未来のすべての時刻で定まります。1の定理が「対象のない空の主張」ではないことの保証です。

トルクは `u = -k ε - D ω` です。`ε` は姿勢誤差クォータニオンのベクトル部、`ω` は角速度、`k > 0`、`D` は正定値行列です。式に慣性行列 `J` が入らないので、**衛星の質量分布を正確に知らなくても結論が成り立ちます**。

### 人が確かめる箇所

証明の正しさは Lean が判定します。人が読む必要があるのは、次の2か所だけです。

- [`SpaceflightMath/Statement.lean`](SpaceflightMath/Statement.lean): 運動方程式と用語の定義（約50行、証明なし）
- [`SpaceflightMath/AttitudeControl.lean`](SpaceflightMath/AttitudeControl.lean) の `attitude_control_converges` と、[`SpaceflightMath/Existence.lean`](SpaceflightMath/Existence.lean) の `exists_controlled_motion` の、`:=` より前の部分

符号や係数の書き間違いは [`SpaceflightMath/Conventions.lean`](SpaceflightMath/Conventions.lean) の定理で検査しています。

### この定理が言っていないこと

理想化した剛体モデルについての定理です。トルクの上限、センサーの誤差や遅れ、離散時間の制御、外乱、柔軟構造、ホイールの角運動量、収束の速さ、動く目標の追尾は扱っていません。目標姿勢へ遠回りする場合があること（unwinding）も排除していません。実機の安全性を保証するものではありません。

## English

### What is proved

For a rigid spacecraft with inertia matrix `J`, body angular velocity `ω` and attitude error quaternion `(η, ε)`, under the feedback torque `u = -k ε - D ω`:

1. `attitude_control_converges`: if `J` is symmetric positive definite, `k > 0` and `D` is positive definite, then **every** motion satisfies `ω(t) → 0` and `R(η(t), ε(t)) → I`, from any initial attitude and any initial angular velocity. The control law does not use `J`.
2. `exists_controlled_motion`: from every initial angular velocity and every initial unit quaternion, a motion exists for all `t ≥ 0`.

```lean
theorem attitude_control_converges
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hD : PositiveDefinite D)
    (h : IsControlledMotion J D k ω η ε) :
    Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => rotationMatrix (η t) (ε t)) atTop (𝓝 1)
```

### What a human has to check

Only the definitions in `SpaceflightMath/Statement.lean` and the statements of the two theorems. Sign conventions are cross-checked by the theorems in `SpaceflightMath/Conventions.lean`, in particular `R' = R [ω]ₓ`.

### What is not covered

Actuator saturation, sensor noise or delay, sampled control, disturbance torques, flexible modes, wheel momentum, convergence rates and moving targets. Unwinding (reaching the target by the long way round) is not excluded. This is a theorem about an idealised model, not a safety certificate for flight hardware.

### Method

The energy `k (|ε|² + (1-η)²) + ½ ω·Jω` decreases at rate `ω·Dω`. Two applications of a Barbalat-type lemma (`barbalat`) give `ω → 0` and then `ε → 0`. Existence uses Picard–Lindelöf on a cut-off vector field; the cutoff only changes the speed along trajectories, so the energy bound shows that it is never active.

### Background

The mathematics is classical; the contribution here is the machine-checked proof.

- B. Wie and P. M. Barba, *Quaternion Feedback for Spacecraft Large Angle Maneuvers*, Journal of Guidance, Control, and Dynamics, 1985.
- J. T.-Y. Wen and K. Kreutz-Delgado, *The Attitude Control Problem*, IEEE Transactions on Automatic Control, 1991.

## Build

```sh
lake exe cache get
lake build
lake env lean Audit.lean   # fails if anything beyond the three standard axioms is used
```

Lean and Mathlib versions: v4.37.1.

## Provenance

Statements and proofs were written by Claude (Anthropic) at the request of [@hirokisnd](https://github.com/hirokisnd) and checked by Lean. They have not been reviewed by a control engineer.

License: Apache-2.0.
