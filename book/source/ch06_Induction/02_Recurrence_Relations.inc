.. _recurrences:

Recurrence relations
--------------------

Example
~~~~~~~

A *sequence* of numbers is an indexed list which goes on forever.  Some sequences are defined by
closed formulas.  For example, :math:`a_n=2^n` defines a sequence, the powers of two, with

.. math::

   a_0&=1\\
   a_1&=2\\
   a_2&=4\\
   a_3&=8\\
   a_4&=16\\
   a_5&=32\\
   \ldots

In Lean, we would define this sequence as

.. code-block:: lean

   def a (n : ℕ) : ℕ := 2 ^ n

and Lean will also calculate any term of the sequence we wish:

.. code-block:: lean

   #eval a 20 -- infoview displays `1048576`

However, many important sequences do not have an easy closed formula.  A more flexible way to define
sequences is with a *recursive definition*.  For example, we can define a sequence :math:`(b_n)`
recursively by,

   .. math::

      b_0&=3 \\
      \text{for }n:\mathbb{N},\quad b_{n+1} &= b_n{}^2-2.

The first few terms of this sequence are

.. math::

   b_0&=3\\
   b_1&=b_0{}^2-2\\
   &=3^2-2\\
   &=7\\
   b_2&=b_1{}^2-2\\
   &=7^2-2\\
   &=47\\
   b_3&=b_2{}^2-2\\
   &=47^2-2\\
   &=2207\\
   \ldots

In Lean, we would define this sequence as

.. code-block:: lean

   def b : ℕ → ℤ
     | 0 => 3
     | n + 1 => b n ^ 2 - 2

and Lean will also calculate any term of the sequence we wish (up to the limits of its computational
power!):

.. code-block:: lean

   #eval b 7 -- infoview displays `316837008400094222150776738483768236006420971486980607`

When a sequence is defined recursively, it is convenient to reason about it by induction.

.. admonition:: Problem

   Show that for all :math:`n`, the integer :math:`b_n` is odd.

.. admonition:: Solution

   We will prove this by induction on :math:`n`.

   First, note that

   .. math::

      b_0 &= 3\\
      &=2\cdot 1+1,\\

   so :math:`b_0` is odd.

   Now, let :math:`k` be a natural number and suppose that :math:`b_k` is odd.  Then there exists an
   integer :math:`x` such that :math:`b_k=2x+1`.  We then have,

   .. math::

      b_{k+1} &= b_k{}^2-2\\
      &=(2x+1)^2-2\\
      &=2(2x^2+2x-1)+1,

   so :math:`b_{k+1}` is also odd.

Here is that solution in Lean; note the use of ``rw [b]`` to unfold either piece of the recursive
definition of :math:`b`, as needed.

.. code-block:: lean

   example (n : ℕ) : Odd (b n) := by
     simple_induction n with k hk
     · -- base case
       use 1
       calc b 0 = 3 := by rw [b]
         _ = 2 * 1 + 1 := by numbers
     · -- inductive step
       obtain ⟨x, hx⟩ := hk
       use 2 * x ^ 2 + 2 * x - 1
       calc b (k + 1) = b k ^ 2 - 2 := by rw [b]
         _ = (2 * x + 1) ^ 2 - 2 := by rw [hx]
         _ = 2 * (2 * x ^ 2 + 2 * x - 1) + 1 := by ring

You might like to try giving another proof using the modular-arithmetic characterization of parity;
this will work both in text and in Lean.

Example
~~~~~~~

Here is another recursively defined sequence:

   .. math::

      x_0&=5 \\
      \text{for }n:\mathbb{N},\quad x_{n+1} &= 2x_n-1.

In Lean the definition looks like this:

.. code-block:: lean

   def x : ℕ → ℤ
     | 0 => 5
     | n + 1 => 2 * x n - 1

Work out the first few terms of this sequence (or get Lean to do it for you!).  Here is a property
we can prove about the sequence :math:`(x_n)`:

.. admonition:: Problem

   Show that for all natural numbers :math:`n`, :math:`x_n\equiv 1\mod 4`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.

   For the base case, observe that

   .. math::

      x_0&=5\\
      &=4\cdot 1+1\\
      &\equiv 1 \mod 4.

   For the inductive step, suppose that :math:`x_k\equiv 1\mod 4` for some natural number :math:`k`.
   Then

   .. math::

      x_{k+1}&=2x_k-1\\
      &\equiv 2 \cdot 1-1\mod 4\\
      &=1

   also.

Write out the two parts of the proof of this statement in Lean.

.. code-block:: lean

   example (n : ℕ) : x n ≡ 1 [ZMOD 4] := by
     simple_induction n with k IH
     · -- base case
       sorry
     · -- inductive step
       sorry

Example
~~~~~~~

Sometimes, a sequence defined recursively can *also* be given a closed form expression.  This is the
case for the sequence :math:`(x_n)` from the previous problem.

.. admonition:: Problem

   Show that for all natural numbers :math:`n`, :math:`x_n=2^{n+2}+1`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.

   For the base case, note that as desired,

   .. math::

      x_0&= 5\\
      &=2^{0+2}+1.

   For the inductive step, suppose that :math:`x_k=2^{k+2}+1` for some natural number :math:`k`.
   Then

   .. math::

      x_{k+1}&=2x_k-1\\
      &=2(2^{k+2}+1)-1\\
      &=2^{(k+1)+2}+1.

.. code-block:: lean

   example (n : ℕ) : x n = 2 ^ (n + 2) + 1 := by
     simple_induction n with k IH
     · -- base case
       calc x 0 = 5 := by rw [x]
         _ = 2 ^ (0 + 2) + 1 := by numbers
     · -- inductive step
       calc x (k + 1) = 2 * x k - 1 := by rw [x]
         _ = 2 * (2 ^ (k + 2) + 1) - 1 := by rw [IH]
         _ = 2 ^ ((k + 1) + 2) + 1 := by ring

.. _triangle:

Example
~~~~~~~

Here is one more recursively defined sequence:

   .. math::

      A_0&=0 \\
      \text{for }n:\mathbb{N},\quad A_{n+1} &= A_n + (n + 1).

.. code-block:: lean

   def A : ℕ → ℚ
     | 0 => 0
     | n + 1 => A n + (n + 1)

Let's work out the first terms of this sequence:

   .. math::

      A_0&=0 \\
      A_1&=A_0+1 \\
      &=1\\
      A_2&=A_1+2 \\
      &=1+2\\
      &=3\\
      A_3&=A_2+3 \\
      &=3+3\\
      &=6\\
      A_4&=A_3+4 \\
      &=6+4\\
      &=10\\
      \ldots

Note the pattern: first we added 1, then 2, then 3, then 4.  So in fact

   .. math::

      A_1&=1 \\
      A_2&=1+2 \\
      A_3&=1+2+3 \\
      A_4&=1+2+3+4\\
      \ldots

The term :math:`A_n` of the sequence represents the sum of the numbers from 1 to :math:`n`.

.. admonition:: Problem

   Show that for all natural numbers :math:`n`,

   .. math::

      A_n=\frac{n(n+1)}{2}.

.. admonition:: Solution

   We prove this by induction on :math:`n`.  First note that

   .. math::

      A_0&=0\\
      &=\frac{0(0+1)}{2}.

   This establishes the base case.  Now, let :math:`k` be a natural number and suppose that
   :math:`A_k=\frac{k(k+1)}{2}`.  We then have

   .. math::

      A_{k+1}&=A_k+(k+1)\\
      &=\frac{k(k+1)}{2}+(k+1)\\
      &=\frac{k(k+1)+2(k+1)}{2}\\
      &=\frac{(k+1)\cdot[(k+1)+1]}{2}.

Here it is in Lean, written with one fewer step because Lean is better at algebra than humans are.

.. code-block:: lean

   example (n : ℕ) : A n = n * (n + 1) / 2 := by
     simple_induction n with k IH
     · -- base case
       calc A 0 = 0 := by rw [A]
         _ = 0 * (0 + 1) / 2 := by numbers
     · -- inductive step
       calc
         A (k + 1) = A k + (k + 1) := by rw [A]
         _ = k * (k + 1) / 2 + (k + 1) := by rw [IH]
         _ = (k + 1) * (k + 1 + 1) / 2 := by ring

.. _factorial:

Example
~~~~~~~

We built the previous sequence by adding 1, then 2, then 3, etc.  What if we do the same thing but
for multiplication?  This gives the so-called *factorial* function, with ":math:`n` factorial"
denoted :math:`n!`.

   .. math::

      0!&=1 \\
      \text{for }n:\mathbb{N},\quad(n+1)! &= (n + 1)\cdot n!

.. code-block:: lean

   def factorial : ℕ → ℕ
     | 0 => 1
     | n + 1 => (n + 1) * factorial n

   notation:10000 n "!" => factorial n

So

   .. math::

      1!&=1 \\
      2!&=2\cdot 1 \\
      3!&=3\cdot 2\cdot 1 \\
      4!&=4\cdot 3\cdot 2\cdot 1.\\
      \ldots

Concretely,

   .. math::

      0!&=1 \\
      1!&=1\cdot A_0 \\
      &=1\cdot 1 \\
      &=1\\
      2!&=2\cdot A_1 \\
      &=2\cdot 1 \\
      &=2\\
      3!&=3\cdot A_2 \\
      &=3\cdot 2 \\
      &=6\\
      4!&=4\cdot A_3 \\
      &=4\cdot 6 \\
      &=24\\
      \ldots

.. admonition:: Problem

   Let :math:`n` be a natural number.  Show that every natural number :math:`d` with
   :math:`1\le d\le n` is a factor of :math:`n!`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.  For the base case, :math:`n=0`, the statement is
   vacuous, since there is no natural number :math:`d` with :math:`1\le d\le 0`.

   Let :math:`k` be a natural number and suppose that every natural number :math:`d` with
   :math:`1\le d\le k` is a factor of :math:`k!`.  Now let :math:`d` be a natural number with
   :math:`1\le d\le k+1`.  We must show that :math:`d` is a factor of :math:`(k+1)!`.

   **Case 1** (:math:`d=k+1`): We have that

   .. math::

      (k+1)!&=(k+1)\cdot k!\\
      &=d\cdot k!,

   so :math:`d` is a factor of :math:`(k+1)!`.

   **Case 1** (:math:`d<k+1`): Then :math:`d\le k`, so by the inductive hypothesis :math:`d` is a
   factor of :math:`k!`.  Therefore there exists a natural number :math:`x` such that :math:`k!=dx`.
   We then have

   .. math::

      (k+1)!&=(k+1)\cdot k!\\
      &=(k+1)\cdot dx\\
      &=d\cdot (k+1)x,

   so :math:`d` is a factor of :math:`(k+1)!`.

Here is the same proof in Lean.  We record it for future use under the name ``dvd_factorial``.

.. code-block:: lean

   example (n : ℕ) : ∀ d, 1 ≤ d → d ≤ n → d ∣ n ! := by
     simple_induction n with k IH
     · -- base case
       intro k hk1 hk
       interval_cases k
     · -- inductive step
       intro d hk1 hk
       obtain hk | hk : d = k + 1 ∨ d < k + 1 := eq_or_lt_of_le hk
       · -- case 1: `d = k + 1`
         sorry
       · -- case 2: `d < k + 1`
         sorry

.. _factorial_lower_bound:

Example
~~~~~~~

.. admonition:: Problem

   Show that for all natural numbers :math:`n`, we have :math:`(n+1)!\ge 2^n`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.

   For the base case,

   .. math::

      (0+1)!&=(0+1)\cdot 0!\\
      &= (0+1)\cdot 1\\
      &\ge 2 ^ 0.

   For the inductive step, suppose that for some natural number :math:`k`, :math:`(k+1)!\ge 2^k`.
   Then

   .. math::

      (k+1+1)!&=(k+1+1)\cdot (k+1)!\\
      &\ge(k+1+1)\cdot 2^k\\
      &= k\cdot 2^k+2\cdot 2^k\\
      &\ge 2\cdot 2^k\\
      &=2 ^ {k+1}.

.. code-block:: lean

   example (n : ℕ) : (n + 1)! ≥ 2 ^ n := by
     sorry

Exercises
~~~~~~~~~

1. Consider the sequence :math:`(c_n)` defined recursively by,

   .. math::

      c_0&=7 \\
      \text{for }n:\mathbb{N},\quad c_{n+1} &= 3c_n-10.

   Show that for all natural numbers :math:`n`, the integer :math:`c_n` is odd.

   .. code-block:: lean

      def c : ℕ → ℤ
        | 0 => 7
        | n + 1 => 3 * c n - 10

      example (n : ℕ) : Odd (c n) := by
        sorry

2. Let the sequence :math:`(c_n)` be defined as in the previous problem.  Show that for all
   :math:`n`, :math:`c_n=2\cdot 3^n+5`.

   .. code-block:: lean

      example (n : ℕ) : c n = 2 * 3 ^ n + 5 := by
        sorry

3. Consider the sequence :math:`(y_n)` defined recursively by,

   .. math::

      y_0&=2 \\
      \text{for }n:\mathbb{N},\quad y_{n+1} &= y_n{}^2.

   Show that for all natural numbers :math:`n`, :math:`y_n=2^{2^n}`.

   .. code-block:: lean

      def y : ℕ → ℕ
        | 0 => 2
        | n + 1 => (y n) ^ 2

      example (n : ℕ) : y n = 2 ^ (2 ^ n) := by
        sorry

4. Consider the sequence :math:`(B_n)` defined recursively by,

   .. math::

      B_0&=0 \\
      \text{for }n:\mathbb{N},\quad B_{n+1} &= B_n+(n+1)^2.

   Thus :math:`B_n` represents the sum :math:`1^2+2^2+3^2+\cdots+n^2`.
   Show that for all natural numbers :math:`n`,

   .. math::

      B_n=\frac{n(n+1)(2n+1)}{6}.

   .. code-block:: lean

      def B : ℕ → ℚ
        | 0 => 0
        | n + 1 => B n + (n + 1 : ℚ) ^ 2

      example (n : ℕ) : B n = n * (n + 1) * (2 * n + 1) / 6 := by
        sorry

5. Consider the sequence :math:`(S_n)` defined recursively by,

   .. math::

      S_0&=1 \\
      \text{for }n:\mathbb{N},\quad S_{n+1} &= S_n+\frac{1}{2^{n+1}}.

   Thus :math:`S_n` represents the sum :math:`1+\frac{1}{2}+\frac{1}{4}+\cdots+\frac{1}{2^n}`.
   Show that for all natural numbers :math:`n`,

   .. math::

      S_n=2-\frac{1}{2^n}.

   .. code-block:: lean

      def S : ℕ → ℚ
        | 0 => 1
        | n + 1 => S n + 1 / 2 ^ (n + 1)

      example (n : ℕ) : S n = 2 - 1 / 2 ^ n := by
        sorry

6. Show that :math:`n!` is strictly positive, for all natural numbers :math:`n`.

   We record this for future use under the name ``factorial_pos``.

   .. code-block:: lean

      example (n : ℕ) : 0 < n ! := by
        sorry

7. Show that :math:`n!` is even for all :math:`n\geq 2`.  Use induction from the starting point 2
   (see :numref:`Example %s <induction_starting_point>`).

   .. code-block:: lean

      example {n : ℕ} (hn : 2 ≤ n) : Nat.Even (n !) := by
        sorry

8. Show that for all natural numbers :math:`n`, :math:`(n+1)!\le (n+1)^n`.

   (Compare with :numref:`Example %s <factorial_lower_bound>`.)

   .. code-block:: lean

      example (n : ℕ) : (n + 1) ! ≤ (n + 1) ^ n := by
        sorry
