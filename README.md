# Degeneracy and complete minors in graphs of girth at least eleven

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. December 10, 2026.

Every nonempty finite simple graph of girth at least eleven has degeneracy at most $h(G)-1$, where $h(G)$ is the largest order of a complete minor. Ordinary coloring, list coloring, painting, and correspondence coloring therefore each require at most $h(G)$ colors. A forest with an edge gives equality at $h=2$. Odd cycles of length at least eleven give equality at $h=3$. The proof uses radius-two contractions and explicit minor-density thresholds and is independent of both certificate tables. [Manuscript (PDF)](girth_eleven_exact_dp_hadwiger.pdf) | [LaTeX source](girth_eleven_exact_dp_hadwiger.tex)

## Other results

| Hypothesis | Bound for each of the four coloring parameters, with $h=h(G)$ |
| --- | --- |
| Girth at least seven | $\le 2h$ |
| Girth at least six | $\le 6h-1$ |
| Girth at least five | $<31h/5$ |
| No $C_4$, with triangles allowed | $<19h/3$ |
| Codegree at most two or three | $<35h/4$ or $<37h/4$, respectively |
| Codegree at most six | $<99h/10$ |
| Codegree at most $s$ and $h\ge 2^{80}s^4$ | $\le h$ |
| Codegree at most $s$, all $h\ge1$ | $\le(650+32\log_2 s)h$ |

For all graphs with $1\le h\le10000$, every nonempty minor has average degree less than $20h-4$. If $s_{10}$ denotes the maximum induced short-cycle rank per vertex, a graph with chromatic number $k$ satisfies $k(k-3-2s_{10})\le D-2$ for any minor average-degree cap $D\ge2$. Independent blow-ups of graphs of girth at least eleven consequently have chromatic number $O(\sqrt{h}(\ln(2h))^{1/4})$ at arbitrary multiplicities. At each fixed $k\ge5$ there are triangle-free $k$-vertex-critical graphs whose independent seven-cycles outnumber any prescribed multiple of $h|V|$.

## Reproducing the paper

Run the following commands from this directory. Tectonic builds the PDF. The verifier requires Python 3.8 or later and uses only the standard library.

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic girth_eleven_exact_dp_hadwiger.tex
PYTHONHASHSEED=17 python3 -B -W error verify_girth_eleven_exact_dp_hadwiger.py
PYTHONHASHSEED=913 python3 -B -W error verify_girth_eleven_exact_dp_hadwiger.py --output - | cmp verification_summary.json -
```

The verifier writes its report after all checks pass. Use `--output PATH` for a different destination or `--output -` for standard output. [Verification script](verify_girth_eleven_exact_dp_hadwiger.py) | [Exact results](verification_summary.json)

The 45 intervals in Appendix A cover 8,676 dense-host bins, with 180 codegree witnesses and 135 mixed-contraction witnesses. The 42 intervals in Appendix B cover 7,367 more bins. Three refined caps use 257 individual host orders across the four alternatives, including 11 orders requiring the peeling argument. The program also checks the rational comparisons in both proofs of the girth-eleven theorem.

The small-graph checks compute the chromatic number, Hadwiger number and maximum average degree of a minor for all 1,100 labeled graphs through order five, including the empty graph. They construct private cycle coordinates in all 17 critical graphs in that domain. Further examples test exact painting and correspondence bounds, radius-one and radius-two contractions, the 64 three-cell cores, and the 23-vertex critical gadget. The analytic arguments for arbitrary graphs and the existence proofs appear in the manuscript.

## Citation and licenses

The citation metadata identifies the paper as the preferred citation. The manuscript, documentation, metadata and verification data use CC BY 4.0. The Python source uses the MIT License. [Citation](CITATION.cff) | [Deposit metadata](.zenodo.json) | [Licenses](LICENSE)
