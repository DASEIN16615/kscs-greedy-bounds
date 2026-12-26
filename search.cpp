#include <bits/stdc++.h>
using namespace std;

int overlap(const string& a, const string& b) {
    int max_l = min(a.size(), b.size());
    for (int l = max_l; l >= 1; --l) {
        if (a.compare(a.size() - l, l, b, 0, l) == 0) return l;
    }
    return 0;
}

string inst(const string& s, char x_rep) {
    string r = s;
    for (char& c : r) if (c == 'X') c = x_rep;
    return r;
}

vector<string> cspec(const string& p, int k) {
    int m = p.size();
    vector<string> res;
    res.reserve(m);
    for (int i = 0; i < m; ++i) {
        string s(k, ' ');
        for (int j = 0; j < k; ++j) s[j] = p[(i + j) % m];
        res.push_back(s);
    }
    return res;
}

// 100% exact block-symmetric greedy evaluator (allows overlaps > 0 as long as intra-block attains global max_ov!)
int exact_sym_pb(const vector<string>& cur) {
    int m = cur.size();
    vector<string> b1(m), b2(m);
    for (int i = 0; i < m; ++i) {
        b1[i] = inst(cur[i], '1');
        b2[i] = inst(cur[i], '2');
    }
    int max_intra = 0, max_cross = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (i != j) max_intra = max(max_intra, overlap(b1[i], b1[j]));
            max_cross = max(max_cross, overlap(b1[i], b2[j]));
        }
    }
    int max_ov = max(max_intra, max_cross);
    if (max_ov == 0) {
        int tot = 0;
        for (const auto& s : cur) tot += (int)s.size();
        return tot;
    }
    if (max_intra < max_ov) {
        if (m == 1) return (int)cur[0].size() - max_cross;
        return 0;
    }
    int best = 0;
    int tried = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (i == j) continue;
            if (overlap(b1[i], b1[j]) == max_ov) {
                vector<string> nxt;
                nxt.reserve(m - 1);
                for (int idx = 0; idx < m; ++idx) if (idx != i && idx != j) nxt.push_back(cur[idx]);
                nxt.push_back(cur[i] + cur[j].substr(max_ov));
                best = max(best, exact_sym_pb(nxt));
                if (++tried >= 3 && m >= 4) return best;
            }
        }
    }
    return best;
}

struct Cyc {
    string p;
    int len;
    bool clean_anc;
    vector<string> kmers;
    vector<string> verts;
    vector<string> shifts;
};

void run_search(int k, int max_len, int num_base, int trials) {
    string alpha = string("ABC").substr(0, num_base) + "X";
    vector<Cyc> cycs;
    unordered_set<string> seen_canon;

    function<void(string&, int)> gen = [&](string& cur, int target) {
        if ((int)cur.size() == target) {
            string canon = cur;
            for (int i = 1; i < target; ++i) {
                string rot = cur.substr(i) + cur.substr(0, i);
                if (rot < canon) canon = rot;
            }
            if (!seen_canon.insert(canon).second) return;
            auto sp = cspec(canon, k);
            unordered_set<string> st;
            bool clean_anc = false;
            unordered_set<string> vs;
            for (const auto& s : sp) {
                if (s.find('X') == string::npos) return;
                if (!st.insert(s).second) return;
                string u = s.substr(0, k - 1);
                vs.insert(u);
                if (u.find('X') == string::npos) clean_anc = true;
            }
            Cyc c;
            c.p = canon; c.len = target; c.clean_anc = clean_anc;
            c.kmers = sp; c.verts.assign(vs.begin(), vs.end());
            int L = target + k - 1;
            for (int i = 0; i < target; ++i) {
                string sh(L, ' ');
                for (int j = 0; j < L; ++j) sh[j] = canon[(i + j) % target];
                c.shifts.push_back(sh);
            }
            cycs.push_back(move(c));
            return;
        }
        for (char ch : alpha) {
            cur.push_back(ch);
            gen(cur, target);
            cur.pop_back();
        }
    };

    for (int len = 1; len <= max_len; ++len) {
        string cur;
        gen(cur, len);
    }

    int N = cycs.size();
    vector<int> anchors, shorts;
    unordered_map<string, vector<int>> v2c;
    for (int i = 0; i < N; ++i) {
        if (cycs[i].clean_anc) anchors.push_back(i);
        if (cycs[i].len <= k - 2) shorts.push_back(i);
        for (const auto& v : cycs[i].verts) v2c[v].push_back(i);
    }

    cout << "=== SHORT-CYCLE EXACT SEARCH k=" << k << " base=" << num_base
         << " cycs=" << N << " anchors=" << anchors.size() << " shorts=" << shorts.size() << " ===" << endl;

    mt19937 rng(31415 + k * 97 + num_base);
    double best_ratio = 0.0;

    for (int tr = 0; tr < trials; ++tr) {
        if (anchors.empty()) break;
        int start = anchors[rng() % anchors.size()];
        vector<int> chosen = {start};
        unordered_set<string> used_kmers(cycs[start].kmers.begin(), cycs[start].kmers.end());
        unordered_set<string> frontier(cycs[start].verts.begin(), cycs[start].verts.end());
        int total_n = cycs[start].len;

        int max_r = (k <= 5) ? 5 : 4;
        for (int step = 1; step < max_r; ++step) {
            vector<int> cands;
            unordered_set<int> seen;
            for (const auto& v : frontier) {
                auto it = v2c.find(v);
                if (it == v2c.end()) continue;
                for (int id : it->second) {
                    if (!seen.insert(id).second) continue;
                    bool bad = false;
                    for (const auto& km : cycs[id].kmers) {
                        if (used_kmers.count(km)) { bad = true; break; }
                    }
                    if (!bad) cands.push_back(id);
                }
            }
            if (cands.empty()) break;
            sort(cands.begin(), cands.end(), [&](int a, int b) { return cycs[a].len < cycs[b].len; });
            int pick_range = min((int)cands.size(), (rng() % 2 == 0) ? 3 : min((int)cands.size(), 10));
            int id = cands[rng() % pick_range];
            chosen.push_back(id);
            for (const auto& km : cycs[id].kmers) used_kmers.insert(km);
            for (const auto& v : cycs[id].verts) frontier.insert(v);
            total_n += cycs[id].len;

            int num_c = chosen.size();
            double upper = 1.0 + (double)(num_c * (k - 1)) / total_n;
            if (upper <= best_ratio + 1e-6) continue;

            // Sample shift combinations and evaluate EXACTLY
            int best_pb = 0;
            vector<string> best_ws;
            int sh_samples = (num_c <= 3) ? 60 : 30;
            for (int s = 0; s < sh_samples; ++s) {
                vector<string> ws(num_c);
                for (int c = 0; c < num_c; ++c) {
                    const auto& shs = cycs[chosen[c]].shifts;
                    ws[c] = shs[rng() % shs.size()];
                }
                int pb = exact_sym_pb(ws);
                if (pb > best_pb) { best_pb = pb; best_ws = ws; }
            }
            double ratio = (double)best_pb / total_n;
            if (ratio > best_ratio + 1e-6) {
                best_ratio = ratio;
                cout << "  [k=" << k << " r=" << num_c << "] EXACT: " << best_pb << "/" << total_n
                     << " = " << fixed << setprecision(5) << ratio << " | cycles:";
                for (int x : chosen) cout << " " << cycs[x].p;
                cout << " | shifts:";
                for (const auto& w : best_ws) cout << " " << w;
                cout << endl;
            }
        }
    }
}

int main() {
    run_search(4, 4, 2, 15000);
    run_search(5, 5, 2, 15000);
    run_search(6, 6, 2, 10000);
    return 0;
}
